#!/usr/bin/env python3
"""Literal small-state evaluator for StreamLog v0.13.16, Sections 3 and 5."""

import copy
import json
import math
import os
import re
import sys
import time
from fractions import Fraction


class Machine:
    def __init__(self, program):
        self.program = program
        self.ext = {x["name"] for x in program.get("ext", [])}
        self.predicates = {x["name"]: x for x in program.get("predicates", [])}
        self.tables = {x["name"]: x for x in program.get("tables", [])}
        self.procedures = {x["name"]: x for x in program.get("procedures", [])}
        self.constructor_order = {}
        ordinal = 0
        for data in program.get("data", []):
            for alt in data.get("alternatives", []):
                self.constructor_order[alt["constructor"]] = ordinal
                ordinal += 1
        for names in (("nil", "cons"), ("none", "some"), ("pair",),
                      ("std::fail", "std::poisoned", "std::closed", "std::dropped", "std::aborted"),
                      ("std::done", "std::failed")):
            for name in names:
                if name not in self.constructor_order:
                    self.constructor_order[name] = ordinal
                    ordinal += 1
        self.fresh_serial = 0
        self.gpu_cache = {}
        self.global_steps = 0
        self.deadline = None

    def check_budget(self):
        if self.deadline is not None and time.monotonic() > self.deadline:
            raise TimeoutError("per-file time budget exceeded")

    # Values and terms -----------------------------------------------------
    def fresh(self, stem="v"):
        self.fresh_serial += 1
        return "__%s%d" % (stem, self.fresh_serial)

    def value_key(self, v):
        if isinstance(v, Fraction):
            return (0, v)
        if isinstance(v, tuple) and v:
            tag = v[0]
            if tag == "str":
                return (1, tuple(ord(c) for c in v[1]))
            if tag == "con":
                return (2, self.constructor_order.get(v[1], 1000000), v[1],
                        tuple(self.value_key(x) for x in v[2]))
            if tag == "set":
                return (3, tuple(self.value_key(x) for x in v[1]))
            if tag == "tuple":
                return (4, tuple(self.value_key(x) for x in v[1]))
            if tag == "name":
                return (5, v[1])
            if tag == "end":
                return (6, v[1], 0 if v[2] == "send" else 1)
            if tag == "write":
                return (7, v[1])
            if tag == "var":
                return (8, v[1])
        return (9, repr(v))

    def make_set(self, values):
        return ("set", tuple(sorted(set(values), key=self.value_key)))

    def term(self, x):
        if not isinstance(x, dict) or "term" not in x:
            raise ValueError("not a neutral term: %r" % (x,))
        tag = x["term"]
        if tag == "var":
            return ("var", x["name"])
        if tag == "int":
            return Fraction(int(x["value"]), 1)
        if tag == "rat":
            return Fraction(x["value"])
        if tag == "string":
            return ("str", x["value"])
        if tag == "con":
            return ("con", x["name"], tuple(self.term(y) for y in x.get("args", [])))
        if tag == "name":
            return ("name", x["name"])
        if tag == "end":
            return ("end", x["name"], x["pole"])
        if tag == "set":
            return self.make_set(self.term(y) for y in x.get("elements", []))
        if tag == "ascription":
            return self.term(x["of"])
        raise ValueError("unknown term form: %r" % tag)

    def term_json(self, v):
        if isinstance(v, Fraction):
            if v.denominator == 1:
                return {"term": "int", "value": str(v.numerator)}
            return {"term": "rat", "value": "%d/%d" % (v.numerator, v.denominator)}
        if v[0] == "var":
            return {"term": "var", "name": v[1]}
        if v[0] == "str":
            return {"term": "string", "value": v[1]}
        if v[0] == "con":
            return {"term": "con", "name": v[1], "args": [self.term_json(x) for x in v[2]]}
        if v[0] == "name":
            return {"term": "name", "name": v[1]}
        if v[0] == "end":
            return {"term": "end", "name": v[1], "pole": v[2]}
        if v[0] == "set":
            return {"term": "set", "elements": [self.term_json(x) for x in v[1]]}
        raise ValueError("not a value term: %r" % (v,))

    def cap(self, x):
        if x["capability"] == "future":
            return ("write", x["name"])
        if x["capability"] == "variable":
            return ("var", x["name"])
        raise ValueError("unknown capability %r" % x)

    def cap_json(self, v):
        if v[0] == "write":
            return {"capability": "future", "name": v[1]}
        if v[0] == "var":
            return {"capability": "variable", "name": v[1]}
        raise ValueError("not a capability: %r" % (v,))

    def deref(self, t, theta):
        seen = set()
        while isinstance(t, tuple) and t and t[0] == "var" and t[1] in theta and t[1] not in seen:
            seen.add(t[1])
            t = theta[t[1]]
        return t

    def apply(self, t, theta):
        t = self.deref(t, theta)
        if isinstance(t, tuple) and t:
            if t[0] == "con":
                return ("con", t[1], tuple(self.apply(x, theta) for x in t[2]))
            if t[0] == "tuple":
                return ("tuple", tuple(self.apply(x, theta) for x in t[1]))
        return t

    def occurs(self, name, t, theta):
        t = self.deref(t, theta)
        if isinstance(t, tuple) and t:
            if t[0] == "var":
                return t[1] == name
            if t[0] == "con":
                return any(self.occurs(name, x, theta) for x in t[2])
            if t[0] == "tuple":
                return any(self.occurs(name, x, theta) for x in t[1])
        return False

    def unify(self, a, b, theta=None):
        theta = {} if theta is None else dict(theta)
        todo = [(a, b)]
        while todo:
            x, y = todo.pop()
            x = self.deref(x, theta)
            y = self.deref(y, theta)
            if x == y:
                continue
            if isinstance(x, tuple) and x and x[0] == "var":
                if self.occurs(x[1], y, theta):
                    return None
                theta[x[1]] = y
                continue
            if isinstance(y, tuple) and y and y[0] == "var":
                if self.occurs(y[1], x, theta):
                    return None
                theta[y[1]] = x
                continue
            if isinstance(x, Fraction) and isinstance(y, Fraction):
                return None
            if isinstance(x, tuple) and isinstance(y, tuple) and x and y and x[0] == y[0]:
                if x[0] == "con" and x[1] == y[1] and len(x[2]) == len(y[2]):
                    todo.extend(zip(x[2], y[2]))
                    continue
                if x[0] == "tuple" and len(x[1]) == len(y[1]):
                    todo.extend(zip(x[1], y[1]))
                    continue
            return None
        return theta

    def apply_ast(self, obj, theta):
        if isinstance(obj, list):
            return [self.apply_ast(x, theta) for x in obj]
        if isinstance(obj, dict):
            if "term" in obj:
                if obj.get("term") in ("name", "end") and obj.get("name") in theta:
                    mapped = theta[obj["name"]]
                    if isinstance(mapped, tuple) and mapped[0] == "name":
                        if obj["term"] == "name": return self.term_json(mapped)
                        return {"term": "end", "name": mapped[1], "pole": obj["pole"]}
                return self.term_json(self.apply(self.term(obj), theta))
            if "capability" in obj:
                c = self.cap(obj)
                if c[0] == "write" and c[1] in theta:
                    mapped = self.apply(("var", c[1]), theta)
                    if isinstance(mapped, tuple) and mapped[0] == "name":
                        c = ("write", mapped[1])
                    elif isinstance(mapped, tuple) and mapped[0] == "write":
                        c = mapped
                elif c[0] == "var":
                    c = self.apply(c, theta)
                return self.cap_json(c)
            return {k: self.apply_ast(v, theta) for k, v in obj.items()}
        return obj

    def ground(self, t):
        return not (isinstance(t, tuple) and t and t[0] == "var") and not self.has_var(t)

    def has_var(self, t):
        if isinstance(t, tuple) and t:
            if t[0] == "var":
                return True
            if t[0] == "con":
                return any(self.has_var(x) for x in t[2])
        return False

    def write_value(self, v):
        if isinstance(v, Fraction):
            return str(v.numerator) if v.denominator == 1 else "%d/%d" % (v.numerator, v.denominator)
        tag = v[0]
        if tag == "str":
            out = '"'
            for ch in v[1]:
                n = ord(ch)
                if ch == '"': out += r'\"'
                elif ch == "\\": out += r"\\"
                elif ch == "\n": out += r"\n"
                elif ch == "\t": out += r"\t"
                elif ch == "\r": out += r"\r"
                elif n < 32 or 127 <= n <= 159 or n in (0x2028, 0x2029, 0xFEFF):
                    out += "\\u{%x}" % n
                else: out += ch
            return out + '"'
        if tag == "con":
            return v[1] if not v[2] else v[1] + "(" + ",".join(self.write_value(x) for x in v[2]) + ")"
        if tag == "set":
            return "{" + ",".join(self.write_value(x) for x in v[1]) + "}"
        if tag == "name":
            return v[1]
        if tag == "end":
            return v[1] + ("+" if v[2] == "send" else "-")
        raise ValueError("cannot write non-value %r" % (v,))

    # Fresh variants and continuation threading ---------------------------
    def collect_vars(self, obj, out):
        if isinstance(obj, list):
            for x in obj: self.collect_vars(x, out)
        elif isinstance(obj, dict):
            if obj.get("term") == "var": out.add(obj["name"])
            if obj.get("capability") == "variable": out.add(obj["name"])
            if isinstance(obj.get("variable"), str): out.add(obj["variable"])
            if isinstance(obj.get("parameters"), list): out.update(x for x in obj["parameters"] if isinstance(x, str))
            for k, v in obj.items():
                if k not in ("name", "variable", "parameters"):
                    self.collect_vars(v, out)

    def collect_bound_names(self, obj, out):
        if isinstance(obj, list):
            for x in obj: self.collect_bound_names(x, out)
        elif isinstance(obj, dict):
            if obj.get("process") in ("new channel", "new future"):
                out.add(obj["name"])
            for v in obj.values(): self.collect_bound_names(v, out)

    def rename_ast(self, obj, vm, nm):
        if isinstance(obj, list):
            return [self.rename_ast(x, vm, nm) for x in obj]
        if isinstance(obj, dict):
            d = {k: self.rename_ast(v, vm, nm) for k, v in obj.items()}
            if d.get("term") == "var": d["name"] = vm.get(d["name"], d["name"])
            elif d.get("term") in ("name", "end"):
                d["name"] = nm.get(d["name"], d["name"])
            if d.get("capability") == "variable": d["name"] = vm.get(d["name"], d["name"])
            elif d.get("capability") == "future": d["name"] = nm.get(d["name"], d["name"])
            if isinstance(d.get("variable"), str): d["variable"] = vm.get(d["variable"], d["variable"])
            if isinstance(d.get("parameters"), list): d["parameters"] = [vm.get(x, x) for x in d["parameters"]]
            if d.get("process") in ("new channel", "new future"):
                d["name"] = nm.get(d["name"], d["name"])
            return d
        return obj

    def fresh_clause(self, clause):
        vs = set()
        self.collect_vars(clause, vs)
        vm = {x: self.fresh("x") for x in vs}
        ns = set()
        self.collect_bound_names(clause, ns)
        nm = {x: self.fresh("n") for x in ns}
        return self.rename_ast(clause, vm, nm)

    def proc_append(self, body, continuation):
        kind = body.get("process")
        if kind == "0": return copy.deepcopy(continuation)
        b = copy.deepcopy(body)
        if kind == "act":
            b["then"] = self.proc_append(b["then"], continuation)
        elif kind == "if":
            b["then"] = self.proc_append(b["then"], continuation)
            b["else"] = self.proc_append(b["else"], continuation)
        elif kind == "on":
            b["then"] = self.proc_append(b["then"], continuation)
            b["else"] = self.proc_append(b["else"], continuation)
        elif kind in ("new channel", "new future"):
            b["in"] = self.proc_append(b["in"], continuation)
        elif kind == "exists":
            b["in"] = self.proc_append(b["in"], continuation)
        elif kind == "par":
            b["left"] = self.proc_append(b["left"], continuation)
            b["right"] = self.proc_append(b["right"], continuation)
        else:
            raise ValueError("cannot thread through process %r" % kind)
        return b

    # Pure search ----------------------------------------------------------
    def query_name_args(self, q):
        return q["predicate"], [self.term(x) for x in q.get("args", [])]

    def make_unify_goal(self, a, b):
        return {"goal": "unify", "left": self.term_json(a), "right": self.term_json(b)}

    def rows_for_table(self, name):
        rows = [tuple(self.term(x) for x in row) for row in self.tables[name].get("rows", [])]
        return sorted(set(rows), key=lambda r: tuple(self.value_key(x) for x in r))

    def builtin_completions(self, name, args):
        # Return tuples for the output positions, in canonical order.
        try:
            if name == "member":
                return [(x,) for x in args[1][1]]
            if name.startswith("int::"):
                op = name.split("::", 1)[1]
                x, y = (int(args[0]), int(args[1])) if len(args) > 1 else (0, 0)
                if op == "add": v = x + y
                elif op == "sub": v = x - y
                elif op == "mul": v = x * y
                elif op == "div":
                    if y == 0: return []
                    v = x // y
                elif op == "mod":
                    if y == 0: return []
                    v = x - y * (x // y)
                else: return []
                return [(Fraction(v),)]
            if name.startswith("rat::"):
                op = name.split("::", 1)[1]
                if op == "make":
                    n, d = int(args[0]), int(args[1])
                    return [] if d == 0 else [(Fraction(n, d),)]
                x = Fraction(args[0])
                if op == "add": v = x + Fraction(args[1])
                elif op == "sub": v = x - Fraction(args[1])
                elif op == "mul": v = x * Fraction(args[1])
                elif op == "div":
                    if args[1] == 0: return []
                    v = x / Fraction(args[1])
                elif op == "num": v = Fraction(x.numerator)
                elif op == "den": v = Fraction(x.denominator)
                elif op == "of_int": v = Fraction(int(args[0]))
                elif op == "floor": v = Fraction(math.floor(x))
                else: return []
                return [(v,)]
            if name.startswith("ord::"):
                op = name.split("::", 1)[1]
                x, y = args
                ok = {"lt": self.value_key(x) < self.value_key(y),
                      "le": self.value_key(x) <= self.value_key(y),
                      "eq": x == y, "ne": x != y}.get(op, False)
                return [()] if ok else []
            if name.startswith("string::"):
                op = name.split("::", 1)[1]
                if op == "length": return [(Fraction(len(args[0][1])),)]
                if op == "concat": return [(("str", args[0][1] + args[1][1]),)]
                if op == "slice":
                    s, i, n = args[0][1], int(args[1]), int(args[2])
                    return [] if i < 0 or n < 0 or i + n > len(s) else [(("str", s[i:i+n]),)]
                if op == "code":
                    s, i = args[0][1], int(args[1])
                    return [] if i < 0 or i >= len(s) else [(Fraction(ord(s[i])),)]
                if op == "of_code":
                    n = int(args[0])
                    return [] if n < 0 or n > 0x10ffff or 0xd800 <= n <= 0xdfff else [(("str", chr(n)),)]
                if op == "of_int": return [(("str", str(int(args[0])),),)]
                if op == "to_int":
                    s = args[0][1]
                    return [] if re.fullmatch(r"-?[0-9]+", s) is None else [(Fraction(int(s)),)]
                return []
            if name.startswith("set::"):
                op = name.split("::", 1)[1]
                if op == "insert": return [(self.make_set(list(args[1][1]) + [args[0]]),)]
                if op == "union": return [(self.make_set(list(args[0][1]) + list(args[1][1])),)]
                if op == "inter": return [(self.make_set(set(args[0][1]) & set(args[1][1])),)]
                if op == "diff": return [(self.make_set(set(args[0][1]) - set(args[1][1])),)]
                if op == "card": return [(Fraction(len(args[0][1])),)]
                if op == "min": return [] if not args[0][1] else [(args[0][1][0],)]
                if op == "max": return [] if not args[0][1] else [(args[0][1][-1],)]
                if op == "to_list":
                    v = ("con", "nil", ())
                    for x in reversed(args[0][1]): v = ("con", "cons", (x, v))
                    return [(v,)]
                return []
        except (IndexError, TypeError, ValueError, ZeroDivisionError):
            return []
        return []

    def is_builtin(self, name):
        return name == "member" or name.startswith(("int::", "rat::", "ord::", "string::", "set::"))

    def relation_positions(self, name):
        if name in self.tables: return []
        pred = self.predicates[name]
        return [i for i, s in enumerate(pred.get("signature", []))
                if s.get("mode") == "+" and s.get("type", {}).get("type") == "set"]

    def instance_for_call(self, name, args):
        return (name, tuple(args[i] for i in self.relation_positions(name)))

    def goal_call(self, name, args):
        return {"goal": "call", "query": {"predicate": name, "args": [self.term_json(x) for x in args]}}

    def call_variant_key(self, name, args):
        vars_seen = {}
        def norm(t):
            if isinstance(t, tuple) and t:
                if t[0] == "var":
                    if t[1] not in vars_seen: vars_seen[t[1]] = len(vars_seen)
                    return ("var", vars_seen[t[1]])
                if t[0] == "con": return ("con", t[1], tuple(norm(x) for x in t[2]))
                if t[0] == "tuple": return ("tuple", tuple(norm(x) for x in t[1]))
            return t
        return (name, tuple(norm(x) for x in args))

    def normalize_search_stack(self, stack):
        # A return marker is removed as part of the transition that completed
        # the called clause, so it adds no rule or scheduling point.
        if not stack: return stack
        out = list(stack)
        while out:
            branch = out[0]
            r, goals = branch[0], branch[1]
            ancestors = branch[2] if len(branch) > 2 else ()
            if not goals or goals[0].get("goal") != "__return": break
            key = goals[0]["key"]
            if ancestors and ancestors[-1] == key: ancestors = ancestors[:-1]
            out[0] = (r, goals[1:], ancestors)
        return out

    def calls_in_goals(self, goals):
        found = []
        for g in goals:
            kind = g.get("goal")
            if kind == "call": found.append(g["query"])
            elif kind == "not": found.append(g["query"])
            elif kind == "aggregate": found.append(g["query"])
        return found

    def aggregate_value(self, agg, rows):
        unique = set(tuple(x) for x in rows)
        if agg == "count": return Fraction(len(unique))
        if agg == "sum": return sum((x[0] for x in unique), Fraction(0))
        if not unique: return None
        firsts = [x[0] for x in unique]
        if agg == "min": return min(firsts, key=self.value_key)
        if agg == "max": return max(firsts, key=self.value_key)
        return None

    def search_step(self, stack, facts=None, fact_mode=False, nested_limit=5000):
        """One ⇝ step, returning the new stack. Answers are left for D-YIELD."""
        if not stack: return stack
        branch = stack[0]
        r, goals = branch[0], branch[1]
        ancestors = branch[2] if len(branch) > 2 else ()
        if not goals: return stack
        rest_stack = stack[1:]
        g = goals[0]
        tail_goals = goals[1:]
        kind = g.get("goal")
        if kind == "unify": return self.normalize_search_stack(self.s_unify(r, g, tail_goals, rest_stack, ancestors))
        if kind == "exists": return self.normalize_search_stack(self.s_exists(r, g, tail_goals, rest_stack, ancestors))
        if kind == "call":
            qname = g["query"]["predicate"]
            if self.is_builtin(qname):
                return self.normalize_search_stack(self.s_builtin(r, g, tail_goals, rest_stack, ancestors))
            return self.normalize_search_stack(self.s_call(r, g, tail_goals, rest_stack, facts, fact_mode, ancestors))
        if kind == "not": return self.normalize_search_stack(self.s_not(r, g, tail_goals, rest_stack, facts, fact_mode, nested_limit, ancestors))
        if kind == "aggregate": return self.normalize_search_stack(self.s_agg(r, g, tail_goals, rest_stack, facts, fact_mode, nested_limit, ancestors))
        raise ValueError("unknown pure goal %r" % kind)

    def s_unify(self, r, g, tail_goals, rest_stack, ancestors):
        theta = self.unify(self.term(g["left"]), self.term(g["right"]))
        if theta is None: return self.s_fail(rest_stack)
        nr = tuple(self.apply(x, theta) for x in r)
        return [(nr, self.apply_ast(tail_goals, theta), ancestors)] + rest_stack

    def s_fail(self, rest_stack):
        return rest_stack

    def s_exists(self, r, g, tail_goals, rest_stack, ancestors):
        theta = {g["variable"]: ("var", self.fresh("x"))}
        nr = tuple(self.apply(x, theta) for x in r)
        return [(nr, self.apply_ast(tail_goals, theta), ancestors)] + rest_stack

    def s_call(self, r, g, tail_goals, rest_stack, facts, fact_mode, ancestors):
        qname, args = self.query_name_args(g["query"])
        if fact_mode:
            children = []
            for row in self.fact_rows(qname, args, facts or {}):
                theta = self.unify(("tuple", tuple(args)), ("tuple", tuple(row)))
                if theta is not None:
                    children.append((tuple(self.apply(x, theta) for x in r), self.apply_ast(tail_goals, theta), ancestors))
            return children + rest_stack
        call_key = self.call_variant_key(qname, args)
        if not fact_mode and call_key in ancestors:
            # The same realized call has recurred along one successful branch.
            # Repeating the successful branch choices yields an infinite path.
            return [(r, [g] + tail_goals, ancestors)] + rest_stack
        if qname in self.tables:
            children = []
            for row in self.rows_for_table(qname):
                goals = [self.make_unify_goal(a, v) for a, v in zip(args, row)] + tail_goals
                children.append((r, goals, ancestors))
            return children + rest_stack
        children = []
        child_ancestors = tuple(ancestors) + (call_key,)
        for clause0 in self.predicates[qname].get("clauses", []):
            clause = self.fresh_clause(clause0)
            theta = {p: a for p, a in zip(clause["parameters"], args)}
            body = self.apply_ast(clause.get("body", []), theta)
            marker = {"goal": "__return", "key": call_key}
            children.append((r, body + [marker] + copy.deepcopy(tail_goals), child_ancestors))
        return children + rest_stack

    def s_builtin(self, r, g, tail_goals, rest_stack, ancestors):
        qname, args = self.query_name_args(g["query"])
        ins, outs = self.builtin_modes(qname, args)
        if any(not self.ground(x) for x in ins): return [(r, [g] + tail_goals, ancestors)] + rest_stack
        children = []
        for completion in self.builtin_completions(qname, args):
            goals = [self.make_unify_goal(args[i], value) for i, value in zip(outs, completion)] + tail_goals
            children.append((r, goals, ancestors))
        return children + rest_stack

    def s_not(self, r, g, tail_goals, rest_stack, facts, fact_mode, nested_limit, ancestors):
        status, _ = self.pure_search(g["query"], facts=facts, fact_mode=fact_mode,
                                     first=True, limit=nested_limit)
        if status == "unknown": raise TimeoutError("could not finish negated-call search")
        if status == "answer": return rest_stack
        if status == "empty": return [(r, tail_goals, ancestors)] + rest_stack
        return [(r, [g] + tail_goals, ancestors)] + rest_stack

    def s_agg(self, r, g, tail_goals, rest_stack, facts, fact_mode, nested_limit, ancestors):
        status, answers = self.pure_search(g["query"], facts=facts, fact_mode=fact_mode,
                                           first=False, limit=nested_limit)
        if status == "unknown": raise TimeoutError("could not finish aggregate search")
        if status == "infinite": return [(r, [g] + tail_goals, ancestors)] + rest_stack
        rows = []
        for eta in answers:
            rows.append(tuple(self.apply(("var", x["variable"]), eta) for x in g.get("tuple", [])))
        value = self.aggregate_value(g["aggregate"], rows)
        if value is None: return rest_stack
        equation = self.make_unify_goal(self.term(g["destination"]), value)
        return [(r, [equation] + tail_goals, ancestors)] + rest_stack

    def builtin_modes(self, name, args):
        if name == "member": return [args[1]], [0]
        if name.startswith("int::") or name.startswith("rat::"):
            op = name.split("::", 1)[1]
            if op == "make": return [args[0], args[1]], [2]
            if op in ("num", "den", "of_int", "floor", "length", "of_code", "of_int", "to_int", "card", "min", "max", "to_list", "insert"):
                if op == "insert": return [args[0], args[1]], [2]
                return [args[0]], [1]
            return [args[0], args[1]], [2]
        if name.startswith("ord::"): return list(args), []
        if name.startswith("string::"):
            op = name.split("::", 1)[1]
            n = {"length": 1, "code": 2, "of_code": 1, "of_int": 1, "to_int": 1,
                 "concat": 2, "slice": 3}.get(op, len(args)-1)
            return list(args[:n]), list(range(n, len(args)))
        if name.startswith("set::"):
            op = name.split("::", 1)[1]
            n = {"insert": 2, "union": 2, "inter": 2, "diff": 2}.get(op, 1)
            return list(args[:n]), list(range(n, len(args)))
        return list(args), []

    def fact_rows(self, name, args, facts):
        relpos = self.relation_positions(name)
        rels = tuple(args[i] for i in relpos)
        if any(not self.ground(x) for x in rels): return []
        key = (name, rels)
        rows = facts.get(key, set())
        return sorted(rows, key=lambda row: tuple(self.value_key(x) for x in row))

    def pure_search(self, query, facts=None, fact_mode=False, first=False, limit=5000):
        name, args = self.query_name_args(query)
        initial = (tuple(args), [self.goal_call(name, args)], ())
        stack = [initial]
        answers = []
        steps = 0
        while stack:
            self.check_budget()
            steps += 1
            if steps > limit: return ("unknown", answers)
            r, goals = stack[0][0], stack[0][1]
            if not goals:
                eta = self.unify(("tuple", tuple(args)), ("tuple", tuple(r)))
                stack = stack[1:]
                stack = self.normalize_search_stack(stack)
                if eta is not None:
                    answers.append(eta)
                    if first: return ("answer", answers)
                continue
            newstack = self.search_step(stack, facts=facts, fact_mode=fact_mode, nested_limit=limit)
            if newstack == stack: return ("infinite", answers)
            stack = newstack
        return ("empty" if not answers else "answers", answers)

    # GPU/table fixpoint ---------------------------------------------------
    def predicate_level_map(self):
        levels = {name: 0 for name in self.predicates}
        changed = True
        rounds = 0
        while changed and rounds < len(levels) * len(levels) + 2:
            rounds += 1
            changed = False
            for name, pred in self.predicates.items():
                want = levels[name]
                for clause in pred.get("clauses", []):
                    for q in self.calls_in_goals(clause.get("body", [])):
                        dep = q["predicate"]
                        if dep in levels:
                            neg = 0
                            # Locate whether this occurrence is negative / aggregate.
                            for goal in clause.get("body", []):
                                if goal.get("goal") in ("not", "aggregate") and goal.get("query") == q:
                                    neg = 1
                            want = max(want, levels[dep] + neg)
                if want > levels[name]: levels[name] = want; changed = True
        return levels

    def reachable_instances(self, root_name, root_rel):
        root = (root_name, tuple(root_rel))
        seen = set()
        todo = [root]
        while todo:
            key = todo.pop()
            if key in seen: continue
            seen.add(key)
            name, rel = key
            if name in self.tables: continue
            pred = self.predicates.get(name)
            if not pred: continue
            relpos = self.relation_positions(name)
            for clause0 in pred.get("clauses", []):
                clause = clause0
                paramvals = {clause["parameters"][i]: rel[j] for j, i in enumerate(relpos)}
                for q in self.calls_in_goals(clause.get("body", [])):
                    dep = q["predicate"]
                    if dep not in self.tables and dep not in self.predicates: continue
                    args = [self.apply(self.term(a), paramvals) for a in q.get("args", [])]
                    dpos = self.relation_positions(dep)
                    drels = tuple(args[i] for i in dpos)
                    if all(self.ground(x) for x in drels):
                        depkey = (dep, drels)
                        if depkey not in seen: todo.append(depkey)
        return seen

    def gpu_extensions(self, name, args):
        relpos = self.relation_positions(name)
        rels = tuple(args[i] for i in relpos)
        root = (name, rels)
        if root in self.gpu_cache: return self.gpu_cache[root]
        instances = self.reachable_instances(name, rels)
        facts = {}
        for key in instances:
            pname, relation = key
            if pname in self.tables:
                facts[key] = set(self.rows_for_table(pname))
            else:
                facts.setdefault(key, set())
        levels = self.predicate_level_map()
        maxlevel = max([levels.get(p, 0) for p, _ in instances] + [0])
        for lev in range(maxlevel + 1):
            keys = sorted((k for k in instances if k[0] in self.predicates and levels.get(k[0], 0) == lev),
                          key=lambda k: (k[0], repr(k[1])))
            while True:
                self.check_budget()
                changed = False
                for key in keys:
                    pname, relation = key
                    pred = self.predicates[pname]
                    relpos0 = self.relation_positions(pname)
                    for clause0 in pred.get("clauses", []):
                        clause = clause0
                        params = clause["parameters"]
                        r = tuple(("var", p) for p in params)
                        rho = {params[i]: relation[j] for j, i in enumerate(relpos0)}
                        r = tuple(self.apply(x, rho) for x in r)
                        body = self.apply_ast(clause.get("body", []), rho)
                        stack = [(r, body, ())]
                        answers, status = self.search_from_stack(stack, facts, fact_mode=True, limit=5000)
                        if status == "unknown": raise TimeoutError("could not finish tabled fixpoint")
                        for row in answers:
                            if all(self.ground(x) for x in row) and row not in facts[key]:
                                facts[key].add(tuple(row)); changed = True
                if not changed: break
        for key, rows in facts.items():
            self.gpu_cache[key] = rows
        return facts.get(root, set())

    def search_from_stack(self, stack, facts=None, fact_mode=False, limit=5000):
        answers = []
        steps = 0
        while stack:
            self.check_budget()
            steps += 1
            if steps > limit: return answers, "unknown"
            r, goals = stack[0][0], stack[0][1]
            if not goals:
                if self.ground_tuple(r): answers.append(tuple(r))
                stack = stack[1:]
                stack = self.normalize_search_stack(stack)
            else:
                stack = self.search_step(stack, facts=facts, fact_mode=fact_mode, nested_limit=limit)
        return answers, "done"

    def ground_tuple(self, row):
        return all(self.ground(x) for x in row)

    def fixed_query_set(self, action):
        query = action["query"]
        name, args = self.query_name_args(query)
        rows = self.gpu_extensions(name, args)
        out = set()
        template = self.term(action["template"])
        for row in rows:
            theta = self.unify(("tuple", tuple(args)), ("tuple", tuple(row)))
            if theta is not None:
                out.add(self.apply(template, theta))
        return self.make_set(out)

    # State and settling ---------------------------------------------------
    def initial_state(self):
        return {"tasks": [{"id": 0, "p": copy.deepcopy(self.program["main"]), "status": "run", "group": None}],
                "phi": {}, "mail": {}, "groups": {}, "nextid": 1}

    def scan_refs(self, obj, bound=None, caps=False):
        bound = set() if bound is None else set(bound)
        refs = set()
        writes = set()
        def val(v):
            if isinstance(v, tuple) and v:
                if v[0] == "name" and v[1] not in bound: refs.add(("name", v[1]))
                elif v[0] == "end" and v[1] not in bound: refs.add(("end", v[1], v[2]))
                elif v[0] == "write" and v[1] not in bound:
                    refs.add(("name", v[1])); writes.add(v[1])
                elif v[0] == "con":
                    for x in v[2]: val(x)
                elif v[0] == "set":
                    for x in v[1]: val(x)
                elif v[0] == "tuple":
                    for x in v[1]: val(x)
        def go(x, bnd):
            if isinstance(x, list):
                for z in x: go(z, bnd)
            elif isinstance(x, dict):
                if "term" in x:
                    val(self.term(x)); return
                if "capability" in x:
                    if x["capability"] == "future" and x["name"] not in bnd: writes.add(x["name"])
                    return
                if x.get("process") in ("new channel", "new future"):
                    nb = set(bnd); nb.add(x["name"])
                    go(x.get("in"), nb)
                    return
                for z in x.values(): go(z, bnd)
            elif isinstance(x, tuple):
                val(x)
        go(obj, bound)
        return refs, writes

    def process_refs(self, task):
        refs, _ = self.scan_refs(task["p"])
        status = task.get("search")
        if task.get("status") == "srch" and status:
            r2, w2 = self.scan_refs(status)
            refs |= r2
        return refs

    def process_writes(self, task):
        _, writes = self.scan_refs(task["p"])
        return writes

    def reached(self, st):
        refs = set()
        for task in st["tasks"]: refs |= self.process_refs(task)
        changed = True
        while changed:
            changed = False
            for kind, n, *pole in list(refs):
                if kind == "name" and n in st["phi"]:
                    entry = st["phi"][n]
                    if isinstance(entry, tuple) and entry[0] == "some":
                        more, _ = self.scan_refs(self.term_json(entry[1]))
                        before = len(refs); refs |= more; changed |= len(refs) != before
                if n in st["mail"] and (kind == "name" or (kind == "end" and pole and pole[0] == "receive")):
                    mb = st["mail"][n]
                    for value, caps in mb["queue"]:
                        more, _ = self.scan_refs(self.term_json(value))
                        before = len(refs); refs |= more; changed |= len(refs) != before
                        for cap in caps:
                            before = len(refs); refs.add(("name", cap[1])); changed |= len(refs) != before
        return refs

    def channel_closed(self, st, c):
        refs = self.reached(st)
        return ("name", c) not in refs and ("end", c, "send") not in refs

    def channel_abandoned(self, st, c):
        refs = self.reached(st)
        return ("name", c) not in refs and ("end", c, "receive") not in refs

    def channel_plainly_abandoned(self, st, c):
        refs = set()
        for task in st["tasks"]: refs |= self.process_refs(task)
        for entry in st["phi"].values():
            if isinstance(entry, tuple) and entry[0] == "some":
                more, _ = self.scan_refs(self.term_json(entry[1])); refs |= more
        for mb in st["mail"].values():
            for value, caps in mb["queue"]:
                more, _ = self.scan_refs(self.term_json(value)); refs |= more
                for cap in caps: refs.add(("name", cap[1]))
        return ("name", c) not in refs and ("end", c, "receive") not in refs

    def error_value(self, err):
        if isinstance(err, tuple) and err and err[0] == "con": return err
        if isinstance(err, str):
            return ("con", "std::" + err, ())
        return err

    def make_error(self, name, inner=None):
        if inner is None: return ("con", "std::" + name, ())
        return ("con", "std::" + name, (self.error_value(inner),))

    def error_text(self, err):
        v = self.error_value(err)
        if v[0] == "con":
            n = v[1].split("::")[-1]
            if not v[2]: return n
            return n + "(" + self.error_text(v[2][0]) + ")"
        return self.write_value(v)

    def task_is_doomed(self, st, task):
        group = task.get("group")
        while group is not None and group in st["groups"]:
            g = st["groups"][group]
            if g.get("mark") is not None: return True
            group = g.get("parent")
        return False

    def group_members(self, st, group):
        def belongs(task_group):
            g = task_group
            while g is not None and g in st["groups"]:
                if g == group: return True
                g = st["groups"][g].get("parent")
            return False
        return [t for t in st["tasks"] if belongs(t.get("group"))]

    def settle(self, st):
        changed = True
        while changed:
            changed = False
            empty = [g for g in st["groups"] if not self.group_members(st, g)]
            if empty:
                empty.sort(key=lambda g: self.group_depth(st, g), reverse=True)
                for gid in empty:
                    if gid not in st["groups"]: continue
                    group = st["groups"].pop(gid)
                    if group["cap"][1] in st["phi"]:
                        if group.get("mark") is None:
                            st["phi"][group["cap"][1]] = ("some", ("con", "std::done", ()))
                        else:
                            err = self.error_value(group["mark"])
                            st["phi"][group["cap"][1]] = ("some", ("con", "std::failed", (err,)))
                    changed = True
            for c, mb in st["mail"].items():
                if mb["queue"] and self.channel_abandoned(st, c):
                    queued = mb["queue"]
                    mb["queue"] = []
                    for _, caps in queued:
                        for cap in caps:
                            if st["phi"].get(cap[1]) is None:
                                st["phi"][cap[1]] = ("err", self.make_error("dropped"))
                    changed = True
        return st

    def group_depth(self, st, gid):
        depth = 0
        while gid is not None and gid in st["groups"]:
            depth += 1
            gid = st["groups"][gid].get("parent")
        return depth

    def r_error(self, st, tid, err):
        ns = copy.deepcopy(st)
        task = self.get_task(ns, tid)
        if task is None: return None, None
        writes = self.process_writes(task)
        for phi in writes:
            if ns["phi"].get(phi) is None:
                ns["phi"][phi] = ("err", self.error_value(err))
        refs = self.process_refs(task)
        for c, mb in ns["mail"].items():
            if mb.get("mark") is None and (("name", c) in refs or ("end", c, "send") in refs):
                mb["mark"] = self.error_value(err)
        grp = task.get("group")
        label = "err(" + self.error_text(err) + ")"
        if grp is not None and grp in ns["groups"]:
            label = "caught(" + self.error_text(err) + ")"
            if ns["groups"][grp].get("mark") is None:
                ns["groups"][grp]["mark"] = self.error_value(err)
            parent_to_mark = True
            for g, entry in ns["groups"].items():
                if g == grp: continue
                parent = entry.get("parent")
                desc = False
                while parent is not None and parent in ns["groups"]:
                    if parent == grp: desc = True; break
                    parent = ns["groups"][parent].get("parent")
                if desc and entry.get("mark") is None:
                    entry["mark"] = self.make_error("aborted")
        ns["tasks"] = [t for t in ns["tasks"] if t["id"] != tid]
        ns = self.settle(ns)
        return ns, label

    def get_task(self, st, tid):
        for t in st["tasks"]:
            if t["id"] == tid: return t
        return None

    def replace_process(self, st, tid, process, status="run"):
        t = self.get_task(st, tid)
        t["p"] = process
        t["status"] = status
        t.pop("search", None)

    # Individual operational rules ---------------------------------------
    def r_end(self, st, task):
        ns = copy.deepcopy(st)
        ns["tasks"] = [t for t in ns["tasks"] if t["id"] != task["id"]]
        return self.settle(ns), "τ"

    def r_halt_success(self):
        return None, "✓"

    def r_halt_deadlock(self):
        return None, "δ"

    def r_par(self, st, task):
        p = task["p"]
        ns = copy.deepcopy(st)
        ns["tasks"] = [t for t in ns["tasks"] if t["id"] != task["id"]]
        for branch in (p["left"], p["right"]):
            tid = ns["nextid"]; ns["nextid"] += 1
            ns["tasks"].append({"id": tid, "p": copy.deepcopy(branch), "status": "run", "group": task.get("group")})
        ns["tasks"].sort(key=lambda t: t["id"])
        return self.settle(ns), "τ"

    def r_newc(self, st, task):
        p = task["p"]
        c = self.fresh("c")
        theta = {p["name"]: ("name", c)}
        inside = self.apply_ast(p["in"], theta)
        ns = copy.deepcopy(st)
        self.replace_process(ns, task["id"], inside)
        ns["mail"][c] = {"queue": [], "capacity": p["capacity"], "mark": None}
        return self.settle(ns), "τ"

    def r_newf(self, st, task):
        p = task["p"]
        phi = self.fresh("f")
        inside = self.apply_ast(p["in"], {p["name"]: ("name", phi)})
        ns = copy.deepcopy(st)
        self.replace_process(ns, task["id"], inside)
        ns["phi"][phi] = None
        return self.settle(ns), "τ"

    def r_exists(self, st, task):
        p = task["p"]
        var = self.fresh("x")
        inside = self.apply_ast(p["in"], {p["variable"]: ("var", var)})
        ns = copy.deepcopy(st); self.replace_process(ns, task["id"], inside)
        return self.settle(ns), "τ"

    def r_unify(self, st, task):
        a = self.term(task["p"]["act"]["left"]); b = self.term(task["p"]["act"]["right"])
        theta = self.unify(a, b)
        if theta is None: return self.r_error(st, task["id"], self.make_error("fail"))
        cont = self.apply_ast(task["p"]["then"], theta)
        ns = copy.deepcopy(st); self.replace_process(ns, task["id"], cont)
        return self.settle(ns), "τ"

    def r_unify_fail(self, st, task):
        return self.r_error(st, task["id"], self.make_error("fail"))

    def channel_parts(self, value):
        if isinstance(value, tuple) and value[0] == "name": return value[1], "both"
        if isinstance(value, tuple) and value[0] == "end": return value[1], value[2]
        return None, None

    def action_message(self, act):
        value = self.term(act["value"])
        caps = [self.cap(c) for c in act.get("capabilities", [])]
        return value, caps

    def r_send(self, st, task, c):
        p = task["p"]; act = p["act"]
        value, caps = self.action_message(act)
        ns = copy.deepcopy(st)
        ns["mail"][c]["queue"].append((value, caps))
        self.replace_process(ns, task["id"], p["then"])
        return self.settle(ns), "τ"

    def r_send_blk(self, st, task, c):
        ns = copy.deepcopy(st); t = self.get_task(ns, task["id"])
        t["status"] = "blk"; t["wait"] = c
        return self.settle(ns), "τ"

    def r_send_gone(self, st, task):
        return self.r_error(st, task["id"], self.make_error("closed"))

    def r_out(self, st, task, channel, value):
        ns = copy.deepcopy(st); self.replace_process(ns, task["id"], task["p"]["then"])
        return self.settle(ns), channel + "!" + self.write_value(value)

    def received_substitution(self, act, value, caps):
        theta = {act["variable"]: value}
        for var, cap in zip(act.get("promises", []), caps): theta[var] = cap
        return theta

    def r_recv(self, st, task, c):
        ns = copy.deepcopy(st)
        msg = ns["mail"][c]["queue"].pop(0)
        theta = self.received_substitution(task["p"]["act"], msg[0], msg[1])
        cont = self.apply_ast(task["p"]["then"], theta)
        self.replace_process(ns, task["id"], cont)
        return self.settle(ns), "τ"

    def r_recv_empty(self, st, task, c):
        ns = copy.deepcopy(st); t = self.get_task(ns, task["id"])
        t["status"] = "waitc"; t["wait"] = c
        return self.settle(ns), "τ"

    def r_recv_end(self, st, task, c):
        mark = st["mail"][c].get("mark")
        err = self.make_error("closed") if mark is None else self.make_error("poisoned", mark)
        return self.r_error(st, task["id"], err)

    def r_on_recv(self, st, task, c):
        ns = copy.deepcopy(st)
        msg = ns["mail"][c]["queue"].pop(0)
        receiver = {"variable": task["p"]["variable"], "promises": task["p"].get("promises", [])}
        theta = self.received_substitution(receiver, msg[0], msg[1])
        cont = self.apply_ast(task["p"]["then"], theta)
        self.replace_process(ns, task["id"], cont)
        return self.settle(ns), "τ"

    def r_on_empty(self, st, task, c):
        ns = copy.deepcopy(st); t = self.get_task(ns, task["id"])
        t["status"] = "waitc"; t["wait"] = c
        return self.settle(ns), "τ"

    def r_on_end(self, st, task):
        ns = copy.deepcopy(st); self.replace_process(ns, task["id"], task["p"]["else"])
        return self.settle(ns), "τ"

    def r_on_err(self, st, task, c):
        mark = st["mail"][c].get("mark")
        return self.r_error(st, task["id"], self.make_error("poisoned", mark))

    def r_in(self, st, task, channel, value):
        ns = copy.deepcopy(st)
        theta = {task["p"]["act"]["variable"]: value}
        self.replace_process(ns, task["id"], self.apply_ast(task["p"]["then"], theta))
        return self.settle(ns), channel + "?" + self.write_value(value)

    def r_on_in(self, st, task, channel, value):
        ns = copy.deepcopy(st)
        theta = {task["p"]["variable"]: value}
        self.replace_process(ns, task["id"], self.apply_ast(task["p"]["then"], theta))
        return self.settle(ns), channel + "?" + self.write_value(value)

    def r_bind(self, st, task, phi, value):
        ns = copy.deepcopy(st); ns["phi"][phi] = ("some", value)
        self.replace_process(ns, task["id"], task["p"]["then"])
        return self.settle(ns), "τ"

    def r_wait_ready(self, st, task, phi):
        value = st["phi"][phi][1]
        theta = {task["p"]["act"]["variable"]: value}
        ns = copy.deepcopy(st); self.replace_process(ns, task["id"], self.apply_ast(task["p"]["then"], theta))
        return self.settle(ns), "τ"

    def r_wait_err(self, st, task, phi):
        return self.r_error(st, task["id"], self.make_error("poisoned", st["phi"][phi][1]))

    def r_wait_susp(self, st, task, phi):
        ns = copy.deepcopy(st); t = self.get_task(ns, task["id"])
        t["status"] = "waitf"; t["wait"] = phi
        return self.settle(ns), "τ"

    def r_wake(self, st, task):
        ns = copy.deepcopy(st); t = self.get_task(ns, task["id"])
        t["status"] = "run"; t.pop("wait", None)
        return self.settle(ns), "τ"

    def call_actuals(self, act):
        return [self.cap(x) if "capability" in x else self.term(x) for x in act.get("args", [])]

    def r_proc(self, st, task):
        act = task["p"]["act"]
        decl = self.procedures[act["procedure"]]
        clause = self.fresh_clause(decl["clauses"][0])
        cont = self.proc_append(clause["body"], task["p"]["then"])
        theta = {param: actual for param, actual in zip(clause["parameters"], self.call_actuals(act))}
        body = self.apply_ast(cont, theta)
        ns = copy.deepcopy(st); self.replace_process(ns, task["id"], body)
        return self.settle(ns), "τ"

    def r_spawn(self, st, task):
        act = task["p"]["act"]
        childp = {"process": "act", "act": {"action": "call", "procedure": act["procedure"],
                  "args": copy.deepcopy(act.get("args", []))}, "then": {"process": "0"}}
        ns = copy.deepcopy(st); self.replace_process(ns, task["id"], task["p"]["then"])
        tid = ns["nextid"]; ns["nextid"] += 1
        ns["tasks"].append({"id": tid, "p": childp, "status": "run", "group": task.get("group")})
        ns["tasks"].sort(key=lambda t: t["id"])
        return self.settle(ns), "τ"

    def r_group(self, st, task):
        act = task["p"]["act"]
        cap = self.cap(act["outcome"])
        ns = copy.deepcopy(st); self.replace_process(ns, task["id"], task["p"]["then"])
        gid = self.fresh("g")
        ns["groups"][gid] = {"parent": task.get("group"), "cap": cap, "mark": None}
        childp = {"process": "act", "act": {"action": "call", "procedure": act["procedure"],
                  "args": copy.deepcopy(act.get("args", []))}, "then": {"process": "0"}}
        tid = ns["nextid"]; ns["nextid"] += 1
        ns["tasks"].append({"id": tid, "p": childp, "status": "run", "group": gid})
        ns["tasks"].sort(key=lambda t: t["id"])
        return self.settle(ns), "τ"

    def r_kill(self, st, task):
        ns, _ = self.r_error(st, task["id"], self.make_error("aborted"))
        return ns, "τ"

    def r_query(self, st, task, kind, query, template=None, dest=None):
        name, args = self.query_name_args(query)
        root = (tuple(args), [self.goal_call(name, args)], ())
        ns = copy.deepcopy(st); t = self.get_task(ns, task["id"])
        t["status"] = "srch"
        t["search"] = {"kind": kind, "args": tuple(args), "query": name,
                        "template": template, "dest": dest, "stack": [root], "answers": []}
        return self.settle(ns), "τ"

    def r_search(self, st, task):
        status = task["search"]
        stack = status["stack"]
        newstack = self.search_step(stack)
        ns = copy.deepcopy(st); t = self.get_task(ns, task["id"]); t["search"]["stack"] = newstack
        return self.settle(ns), "τ"

    def answer_theta(self, status, branch):
        return self.unify(("tuple", tuple(status["args"])), ("tuple", tuple(branch[0]))) or {}

    def r_once_yes(self, st, task):
        status = task["search"]; branch = status["stack"][0]
        theta = self.answer_theta(status, branch)
        cont = self.apply_ast(task["p"]["then"], theta)
        ns = copy.deepcopy(st); self.replace_process(ns, task["id"], cont)
        return self.settle(ns), "τ"

    def r_once_no(self, st, task):
        return self.r_error(st, task["id"], self.make_error("fail"))

    def r_if_yes(self, st, task):
        status = task["search"]; branch = status["stack"][0]
        theta = self.answer_theta(status, branch)
        cont = self.apply_ast(task["p"]["then"], theta)
        ns = copy.deepcopy(st); self.replace_process(ns, task["id"], cont)
        return self.settle(ns), "τ"

    def r_if_no(self, st, task):
        ns = copy.deepcopy(st); self.replace_process(ns, task["id"], task["p"]["else"])
        return self.settle(ns), "τ"

    def r_all_ans(self, st, task):
        status = task["search"]; branch = status["stack"][0]
        theta = self.answer_theta(status, branch)
        value = self.apply(status["template"], theta)
        answers = set(status["answers"]); answers.add(value)
        ns = copy.deepcopy(st); t = self.get_task(ns, task["id"])
        t["search"]["answers"] = sorted(answers, key=self.value_key)
        t["search"]["stack"] = self.normalize_search_stack(status["stack"][1:])
        return self.settle(ns), "τ"

    def finish_all(self, st, task, set_value, rule):
        status = task["search"]
        theta = self.unify(status["dest"], set_value)
        if theta is None:
            return self.r_error(st, task["id"], self.make_error("fail"))
        cont = self.apply_ast(task["p"]["then"], theta)
        ns = copy.deepcopy(st); self.replace_process(ns, task["id"], cont)
        return self.settle(ns), "τ"

    def r_all_done(self, st, task):
        status = task["search"]
        return self.finish_all(st, task, self.make_set(status["answers"]), "all")

    def r_all_fail(self, st, task):
        return self.r_error(st, task["id"], self.make_error("fail"))

    def r_gpu_all(self, st, task):
        act = task["p"]["act"]
        value = self.fixed_query_set(act)
        dest = self.term(act["destination"])
        theta = self.unify(dest, value)
        if theta is None: return self.r_gpu_fail(st, task)
        ns = copy.deepcopy(st); self.replace_process(ns, task["id"], self.apply_ast(task["p"]["then"], theta))
        return self.settle(ns), "τ"

    def r_gpu_fail(self, st, task):
        return self.r_error(st, task["id"], self.make_error("fail"))

    def r_tab_all(self, st, task):
        act = task["p"]["act"]
        value = self.fixed_query_set(act)
        theta = self.unify(self.term(act["destination"]), value)
        if theta is None: return self.r_tab_fail(st, task)
        ns = copy.deepcopy(st)
        self.replace_process(ns, task["id"], self.apply_ast(task["p"]["then"], theta))
        return self.settle(ns), "τ"

    def r_tab_fail(self, st, task):
        return self.r_error(st, task["id"], self.make_error("fail"))

    # Rule dispatch --------------------------------------------------------
    def task_transitions(self, st, task):
        if task["status"] in ("waitf", "waitc", "blk"):
            return self.r_wake_transitions(st, task)
        if self.task_is_doomed(st, task):
            ns, label = self.r_kill(st, task)
            return [(ns, label)]
        if task["status"] == "srch":
            stack = task["search"]["stack"]
            if not stack:
                kind = task["search"]["kind"]
                if kind == "once": return [self.r_once_no(st, task)]
                if kind == "if": return [self.r_if_no(st, task)]
                return [self.r_all_done(st, task)]
            if not stack[0][1]:
                kind = task["search"]["kind"]
                if kind == "once": return [self.r_once_yes(st, task)]
                if kind == "if": return [self.r_if_yes(st, task)]
                return [self.r_all_ans(st, task)]
            return [self.r_search(st, task)]
        p = task["p"]
        kind = p.get("process")
        if kind == "0": return [self.r_end(st, task)]
        if kind == "par": return [self.r_par(st, task)]
        if kind == "new channel": return [self.r_newc(st, task)]
        if kind == "new future": return [self.r_newf(st, task)]
        if kind == "exists": return [self.r_exists(st, task)]
        if kind == "if":
            return [self.r_query(st, task, "if", p["query"])]
        if kind == "on":
            ch = self.term(p["channel"]); c, pole = self.channel_parts(ch)
            if c in self.ext: return []
            if c not in st["mail"]: return []
            mb = st["mail"][c]
            if mb["queue"]: return [self.r_on_recv(st, task, c)]
            if self.channel_closed(st, c):
                if mb.get("mark") is None: return [self.r_on_end(st, task)]
                return [self.r_on_err(st, task, c)]
            return [self.r_on_empty(st, task, c)]
        if kind != "act": raise ValueError("unknown process %r" % kind)
        act = p["act"]; action = act["action"]
        if action == "unify":
            a, b = self.term(act["left"]), self.term(act["right"])
            return [self.r_unify(st, task)] if self.unify(a, b) is not None else [self.r_unify_fail(st, task)]
        if action == "send":
            ch = self.term(act["channel"]); c, pole = self.channel_parts(ch)
            value, caps = self.action_message(act)
            if c in self.ext: return [self.r_out(st, task, c, value)]
            if c not in st["mail"]: return []
            mb = st["mail"][c]; abandoned = self.channel_abandoned(st, c)
            plain = self.channel_plainly_abandoned(st, c)
            out = []
            if len(mb["queue"]) < mb["capacity"] and not plain:
                out.append(self.r_send(st, task, c))
            if len(mb["queue"]) == mb["capacity"] and not abandoned:
                out.append(self.r_send_blk(st, task, c))
            if abandoned:
                out.append(self.r_send_gone(st, task))
            return out
        if action == "receive":
            ch = self.term(act["channel"]); c, pole = self.channel_parts(ch)
            if c in self.ext: return []
            if c not in st["mail"]: return []
            mb = st["mail"][c]
            if mb["queue"]: return [self.r_recv(st, task, c)]
            if self.channel_closed(st, c): return [self.r_recv_end(st, task, c)]
            return [self.r_recv_empty(st, task, c)]
        if action == "resolve":
            cap = self.cap(act["promise"]); value = self.term(act["value"])
            return [self.r_bind(st, task, cap[1], value)] if cap[0] == "write" and st["phi"].get(cap[1]) is None else []
        if action == "wait":
            phi = self.term(act["future"])
            if isinstance(phi, tuple) and phi[0] == "name": phi = phi[1]
            else: return []
            entry = st["phi"].get(phi)
            if entry is None: return [self.r_wait_susp(st, task, phi)]
            if entry[0] == "some": return [self.r_wait_ready(st, task, phi)]
            return [self.r_wait_err(st, task, phi)]
        if action == "call": return [self.r_proc(st, task)]
        if action == "spawn": return [self.r_spawn(st, task)]
        if action == "group": return [self.r_group(st, task)]
        if action == "once": return [self.r_query(st, task, "once", act["query"])]
        if action == "all":
            form = act["form"]
            if form == "all": return [self.r_query(st, task, "all", act["query"], self.term(act["template"]), self.term(act["destination"]))]
            if form == "tabled all": return [self.r_tab_all(st, task)]
            if form == "@gpu all": return [self.r_gpu_all(st, task)]
        raise ValueError("unknown action %r" % action)

    def r_wake_transitions(self, st, task):
        s = task["status"]; wait = task.get("wait")
        enabled = self.task_is_doomed(st, task)
        if s == "waitf":
            enabled = enabled or st["phi"].get(wait) is not None
        elif s == "waitc":
            enabled = enabled or bool(st["mail"][wait]["queue"]) or self.channel_closed(st, wait)
        elif s == "blk":
            mb = st["mail"][wait]
            enabled = enabled or len(mb["queue"]) < mb["capacity"] or self.channel_abandoned(st, wait)
        return [self.r_wake(st, task)] if enabled else []

    # Environment, state identity, and traces -----------------------------
    def input_receiver(self, task):
        if task["status"] != "run": return None
        p = task["p"]
        if p.get("process") == "on":
            channel = self.term(p["channel"])
            c, _ = self.channel_parts(channel)
            return (c, "on") if c in self.ext else None
        if p.get("process") == "act" and p["act"].get("action") == "receive":
            channel = self.term(p["act"]["channel"])
            c, _ = self.channel_parts(channel)
            return (c, "receive") if c in self.ext else None
        return None

    def freeze(self, x):
        if isinstance(x, dict): return tuple((k, self.freeze(v)) for k, v in sorted(x.items()))
        if isinstance(x, list): return tuple(self.freeze(v) for v in x)
        if isinstance(x, set): return tuple(sorted((self.freeze(v) for v in x), key=repr))
        if isinstance(x, tuple): return tuple(self.freeze(v) for v in x)
        return x

    def fingerprint(self, st, input_index):
        return self.freeze((st, input_index))

    def run(self, inputs):
        state = self.initial_state()
        traces = set()
        explored = set()
        self.global_steps = 0
        self.deadline = time.monotonic() + 60.0
        def explore(st, input_index, trace, path):
            self.check_budget()
            self.global_steps += 1
            if self.global_steps > 250000:
                raise TimeoutError("state exploration budget exceeded")
            key = self.fingerprint(st, input_index)
            if key in path:
                # An infinite internal execution contributes its finite visible prefix.
                traces.add(tuple(trace)); return
            memo = (key, tuple(trace))
            if memo in explored: return
            explored.add(memo)
            path2 = dict(path); path2[key] = len(trace)
            tasks = sorted(st["tasks"], key=lambda t: t["id"])
            own = []
            for task in tasks:
                own.extend(self.task_transitions(st, task))
            if own:
                for ns, label in own:
                    newtrace = trace if label == "τ" else trace + [label]
                    if label in ("✓", "δ"):
                        traces.add(tuple(newtrace))
                    elif ns is not None:
                        explore(ns, input_index, newtrace, path2)
                return
            if not st["tasks"]:
                ns, label = self.r_halt_success()
                traces.add(tuple(trace + [label]))
                return
            # The fixed input list is offered only after all program transitions stop.
            i = input_index
            while i < len(inputs):
                item = inputs[i]
                channel = item["channel"]
                receivers = [(t, self.input_receiver(t)) for t in tasks]
                receivers = [(t, info) for t, info in receivers if info and info[0] == channel]
                if receivers:
                    value = self.term(item["value"])
                    for task, info in receivers:
                        if info[1] == "on": ns, label = self.r_on_in(st, task, channel, value)
                        else: ns, label = self.r_in(st, task, channel, value)
                        explore(ns, i + 1, trace + [label], path2)
                    return
                i += 1
            receivers = [self.input_receiver(t) for t in tasks]
            if any(receivers):
                traces.add(tuple(trace))
            else:
                ns, label = self.r_halt_deadlock()
                traces.add(tuple(trace + [label]))
        explore(state, 0, [], {})
        return sorted(traces, key=lambda t: json.dumps(list(t), ensure_ascii=False))


def load_and_run(path):
    with open(path, "r", encoding="utf-8") as f:
        document = json.load(f)
    machine = Machine(document["program"])
    traces = machine.run(document.get("inputs", []))
    case = os.path.splitext(os.path.basename(path))[0]
    return {"case": case, "traces": [list(x) for x in traces]}


def main(argv):
    for path in argv:
        try:
            result = load_and_run(path)
        except Exception:
            result = {"case": os.path.splitext(os.path.basename(path))[0], "traces": None}
        print(json.dumps(result, ensure_ascii=False, separators=(",", ":")))


if __name__ == "__main__":
    main(sys.argv[1:])
