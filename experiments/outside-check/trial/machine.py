#!/usr/bin/env python3
"""A reference machine for StreamLog, after Section 3 of spec.md, version 0.13.13.

    python3 machine.py FILE...

prints for each file one line of JSON: the case and every trace that the program may
show, over every order of the steps of its tasks and every choice that a rule leaves.

How it is built.  A state is <Phi, M, T> with the groups (3.1).  Each rule of 3.3, 3.4,
3.5 and 3.6 is one function with the name of the rule; a rule of the process layer takes a
state and the identity of its actor and returns the list of its transitions, each a pair
(label, state), the empty list where a premise fails.  The machine explores the whole graph
of states from the initial one and then reads off the traces.  Two states that differ only
in the names of channels, futures, groups, tasks and variables are one node of the graph.
"""

import json
import os.path
import re
import sys
import time
from collections import Counter
from fractions import Fraction
from itertools import count

sys.setrecursionlimit(200000)
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)          # integers have no largest value (1.2)


class Budget(Exception):
    """The time for a file is used up; nothing is claimed about the program."""


class Clock:
    def __init__(self, seconds):
        self.end = time.monotonic() + seconds

    def check(self):
        if time.monotonic() > self.end:
            raise Budget()


CLOCK = Clock(1e9)

# ----------------------------------------------------------------------------------------
# Terms (1.3).  Ascriptions are removed when a program is read: (t : tau) is t.
#
#   ('v', i)          variable                 ('n', num, den)   number, in lowest terms
#   ('s', text)       string                   ('k', g, args)    constant or constructor
#   ('set', elems)    set value, ascending     ('x', name)       channel of Ext
#   ('c', n)          channel name c           ('e', n, pole)    its end, pole '+' or '-'
#   ('f', n)          future name              ('w', n)          write capability phi!
#   ('y', i)          promise variable
#   ('bc', i) ('be', i, pole) ('bf', i) ('bw', i)   the same under their nu, not yet allocated
#
# The integers are among the rationals (1.2), so there is one kind of number.
# ----------------------------------------------------------------------------------------

LEAVES = frozenset(("v", "y", "bc", "be", "bf", "bw"))
FRESH = count(10 ** 9)          # variables of normalized processes are 0, 1, 2, ...


def number(x):
    x = Fraction(x)
    return ("n", x.numerator, x.denominator)


def value_of(t):
    return Fraction(t[1], t[2])


def map_term(t, leaf):
    tag = t[0]
    if tag in LEAVES:
        return leaf(t)
    if tag == "k" and t[2]:
        args = tuple([map_term(a, leaf) for a in t[2]])
        return ("k", t[1], args)
    return t


def is_ground(t):
    tag = t[0]
    if tag == "k":
        return all(is_ground(a) for a in t[2])
    return tag not in LEAVES


def leaf_subst(s):
    """The action of a substitution on the leaves.  s maps variables to terms, promise
    variables to capabilities, and bound names to the names allocated for them."""
    def leaf(t):
        i = t[1]
        if i not in s:
            return t
        v = s[i]
        tag = t[0]
        if tag == "v" or tag == "y":
            return v
        if tag == "bc":
            return ("c", v)
        if tag == "be":
            return ("e", v, t[2])
        if tag == "bf":
            return ("f", v)
        return ("w", v)
    return leaf


# Most general unifiers, with the occurs check; set values are atomic (1.3).

def walk(t, s):
    while t[0] == "v" and t[1] in s:
        t = s[t[1]]
    return t


def occurs(i, t, s):
    t = walk(t, s)
    if t[0] == "v":
        return t[1] == i
    if t[0] == "k":
        return any(occurs(i, a, s) for a in t[2])
    return False


def unify(t, u, s):
    """Extends the triangular substitution s in place; False if there is no unifier."""
    todo = [(t, u)]
    while todo:
        a, b = todo.pop()
        a, b = walk(a, s), walk(b, s)
        if a == b:
            continue
        if a[0] == "v":
            if occurs(a[1], b, s):
                return False
            s[a[1]] = b
        elif b[0] == "v":
            if occurs(b[1], a, s):
                return False
            s[b[1]] = a
        elif a[0] == "k" and b[0] == "k" and a[1] == b[1] and len(a[2]) == len(b[2]):
            todo.extend(zip(a[2], b[2]))
        else:
            return False
    return True


def resolve(t, s):
    def leaf(x):
        if x[0] == "v" and x[1] in s:
            return resolve(s[x[1]], s)
        return x
    return map_term(t, leaf)


def mgu(ts, us):
    """mgu of two sequences of terms as an idempotent substitution, or None."""
    s = {}
    for t, u in zip(ts, us):
        if not unify(t, u, s):
            return None
    return {i: resolve(t, s) for i, t in s.items()}


# ----------------------------------------------------------------------------------------
# Goals and processes (1.4, 1.5) are tuples of items.  The scope of a binder is the rest of
# the tuple, and the empty tuple is 0.  `if`, `on` and `par` are the last item of theirs.
#
#   goals      ('unify', t, u) ('call', p, us) ('not', p, us) ('ex', i)
#              ('agg', op, d, zs, p, us)
#   processes  ('send', k, t, ws) ('recv', k, x, ys) ('unify', t, u) ('bind', w, t)
#              ('wait', k, x) ('proc', q, es) ('spawn', q, es) ('group', w, q, es)
#              ('once', p, us) ('all', form, d, t, p, us)
#              ('ex', i) ('newc', i, kappa) ('newf', i)
#              ('if', p, us, P, Q) ('on', k, x, ys, P, Q) ('par', P, Q)
# ----------------------------------------------------------------------------------------

def map_items(items, leaf, bind):
    """Applies `leaf` to the leaves of every term and `bind` to every binder."""
    def m(t):
        return map_term(t, leaf)

    def ms(ts):
        return tuple([map_term(t, leaf) for t in ts])

    out = []
    for it in items:
        tag = it[0]
        if tag == "unify":
            new = (tag, m(it[1]), m(it[2]))
        elif tag in ("call", "not", "proc", "spawn", "once"):
            new = (tag, it[1], ms(it[2]))
        elif tag == "ex" or tag == "newf":
            new = (tag, bind(it[1]))
        elif tag == "agg":
            zs = tuple([bind(z) for z in it[3]])
            new = (tag, it[1], m(it[2]), zs, it[4], ms(it[5]))
        elif tag == "send":
            new = (tag, m(it[1]), m(it[2]), ms(it[3]))
        elif tag == "recv":
            k = m(it[1])
            new = (tag, k, bind(it[2]), tuple([bind(y) for y in it[3]]))
        elif tag == "bind":
            new = (tag, m(it[1]), m(it[2]))
        elif tag == "wait":
            new = (tag, m(it[1]), bind(it[2]))
        elif tag == "group":
            new = (tag, m(it[1]), it[2], ms(it[3]))
        elif tag == "all":
            new = (tag, it[1], m(it[2]), m(it[3]), it[4], ms(it[5]))
        elif tag == "newc":
            new = (tag, bind(it[1]), it[2])
        elif tag == "if":
            new = (tag, it[1], ms(it[2]), map_items(it[3], leaf, bind), map_items(it[4], leaf, bind))
        elif tag == "on":
            k = m(it[1])
            x, ys = bind(it[2]), tuple([bind(y) for y in it[3]])
            new = (tag, k, x, ys, map_items(it[4], leaf, bind), map_items(it[5], leaf, bind))
        elif tag == "par":
            new = (tag, map_items(it[1], leaf, bind), map_items(it[2], leaf, bind))
        else:
            raise ValueError("item " + str(tag))
        out.append(new)
    return tuple(out)


def subst(items, s):
    """Substitution.  No capture is possible: all binders of a process or goal are apart from
    its free variables (normalize, variant), and a term put in has variables of the task."""
    return map_items(items, leaf_subst(s), lambda i: i) if s else items


def variant(items, params):
    """A fresh variant of a clause: parameters, bound variables and bound names (1.7)."""
    new = {}

    def bind(i):
        if i not in new:
            new[i] = next(FRESH)
        return new[i]

    ps = [bind(i) for i in params]
    return ps, map_items(items, lambda t: (t[0], bind(t[1])) + t[2:], bind)


def thread(B, P):
    """B |> P, continuation threading (1.7).  The side conditions hold since B is a variant."""
    if B and B[-1][0] == "if":
        _, p, us, P1, P2 = B[-1]
        return B[:-1] + (("if", p, us, thread(P1, P), thread(P2, P)),)
    if B and B[-1][0] == "on":
        _, k, x, ys, P1, P2 = B[-1]
        return B[:-1] + (("on", k, x, ys, thread(P1, P), thread(P2, P)),)
    return B + P


def collect_names(x, acc):
    """Adds the free names of a term, goal or process to acc: ('c', n), ('+', n), ('-', n) and
    ('f', n) are four different names.  A write capability counts as an occurrence of its
    future (1.7).  A name under its own nu is ('bc', i), ... here and is not free."""
    if type(x) is tuple and x:
        h = x[0]
        if h == "c":
            acc.add(("c", x[1]))
        elif h == "e":
            acc.add((x[2], x[1]))
        elif h == "f" or h == "w":
            acc.add(("f", x[1]))
        else:
            for y in x:
                collect_names(y, acc)
    return acc


def free_write_capabilities(items):
    """fwc(P) (3.3): from every bind, every promise argument of a call, spawn or group, the
    capability given to a group, every capability of a send; union over all subprocesses.
    A capability under its own nu is ('bw', i) and is not collected."""
    acc = set()

    def add(w):
        if w[0] == "w":
            acc.add(w[1])

    def visit(items):
        for it in items:
            tag = it[0]
            if tag == "bind":
                add(it[1])
            elif tag in ("proc", "spawn"):
                for e in it[2]:
                    add(e)
            elif tag == "group":
                add(it[1])
                for e in it[3]:
                    add(e)
            elif tag == "send":
                for w in it[3]:
                    add(w)
            elif tag == "if":
                visit(it[3])
                visit(it[4])
            elif tag == "on":
                visit(it[4])
                visit(it[5])
            elif tag == "par":
                visit(it[1])
                visit(it[2])
    visit(items)
    return frozenset(acc)


def numbering():
    """Renames variables and bound names to 0, 1, 2, ... in the order of their occurrence."""
    new = {}

    def bind(i):
        if i not in new:
            new[i] = len(new)
        return new[i]
    return (lambda t: (t[0], bind(t[1])) + t[2:]), bind


def abstract(x, seen):
    """x with each channel and future replaced by its place in the list `seen`."""
    if type(x) is not tuple:
        return x
    if x:
        h = x[0]
        if h == "c" or h == "f" or h == "w" or h == "e":
            key = ("f" if h == "w" or h == "f" else "c", x[1])
            if key not in seen:
                seen[key] = len(seen)
            return (h, seen[key]) + x[2:]
    return tuple([abstract(y, seen) for y in x])


class Interned:
    """Equal contents are one object, so that comparing and hashing them is cheap."""
    table = {}
    shapes = {}

    @classmethod
    def shape(cls, x):
        return cls.shapes.setdefault(x, len(cls.shapes))


class Proc(Interned):
    """A process of a task, up to the names of its variables."""
    __slots__ = ("items", "fn", "fwc", "shape_id", "refs")
    table = {}

    @staticmethod
    def of(items):
        items = map_items(items, *numbering())
        p = Proc.table.get(items)
        if p is None:
            p = Proc()
            p.items = items
            p.fn = frozenset(collect_names(items, set()))
            p.fwc = free_write_capabilities(items)
            seen = {}
            p.shape_id = Interned.shape(abstract(items, seen))
            p.refs = tuple(seen)
            Proc.table[items] = p
        return p


class Branch(Interned):
    """A branch (r, G) of a search, up to variants (3.4)."""
    __slots__ = ("r", "G", "shape_id", "refs")
    table = {}

    @staticmethod
    def of(r, G):
        leaf, bind = numbering()
        r = tuple([map_term(t, leaf) for t in r])
        key = (r, map_items(G, leaf, bind))
        x = Branch.table.get(key)
        if x is None:
            x = Branch()
            x.r, x.G = key
            seen = {}
            x.shape_id = Interned.shape(abstract(key, seen))
            x.refs = tuple(seen)
            Branch.table[key] = x
        return x


class Search(Interned):
    """srch(Xi, A): a stack of branches, the top first, and the set of the values collected."""
    __slots__ = ("stack", "answers", "shape_id", "refs")
    table = {}

    @staticmethod
    def of(stack, answers):
        key = (stack, answers)
        x = Search.table.get(key)
        if x is None:
            x = Search()
            x.stack, x.answers = key
            x.shape_id = Interned.shape(("search", tuple([y.shape_id for y in stack]), answers))
            x.refs = tuple([n for y in stack for n in y.refs])
            Search.table[key] = x
        return x


# ----------------------------------------------------------------------------------------
# Programs (1.6, FORMAT.md)
# ----------------------------------------------------------------------------------------

PRELUDE = [                                                                   # 1.9
    ("list", ["nil", "cons"]),
    ("option", ["none", "some"]),
    ("pair", ["pair"]),
    ("std::error", ["std::fail", "std::poisoned", "std::closed", "std::dropped", "std::aborted"]),
    ("std::outcome", ["std::done", "std::failed"]),
]
PRELUDE_ARGS = {                    # constructor -> (parameters of the type, argument types)
    "nil": (["α"], []), "cons": (["α"], ["α", ("list", "α")]),
    "none": (["α"], []), "some": (["α"], ["α"]),
    "pair": (["α", "β"], ["α", "β"]),
}


class Program:
    def __init__(self, j):
        self.rank = {}              # constructor -> its place in its declaration, for the order
        for _, cons in PRELUDE:
            for n, g in enumerate(cons):
                self.rank[g] = n
        self.data = {}
        for d in j.get("data", []):
            self.data[d["name"]] = d
            for n, alt in enumerate(d["alternatives"]):
                self.rank[alt["constructor"]] = n
        self.ext = {c["name"]: c["type"] for c in j.get("ext", [])}
        self.ids = count()
        self.pred = {}              # name -> (modes, [(parameters, goal)])
        self.tables = set()
        for p in j.get("predicates", []):
            modes = tuple([a["mode"] for a in p["signature"]])
            self.pred[p["name"]] = (modes, [self.pure_clause(c) for c in p["clauses"]])
        for t in j.get("tables", []):
            self.tables.add(t["name"])
            self.pred[t["name"]] = ("-" * len(t["signature"]), self.row_clauses(t))
        self.proc = {}              # name -> (parameters, body)
        for q in j.get("procedures", []):
            self.proc[q["name"]] = self.procedure_clause(q["clauses"][0])
        self.main = self.process(j["main"], {})
        self.extensions = {}

    # -- terms

    def term(self, t, env):
        k = t["term"]
        if k == "var":
            return ("v", env[("var", t["name"])])
        if k == "int" or k == "rat":
            return number(Fraction(t["value"]))
        if k == "string":
            return ("s", t["value"])
        if k == "con":
            return ("k", t["name"], tuple([self.term(a, env) for a in t["args"]]))
        if k == "name":
            kind = env.get(("name", t["name"]))
            if kind is None:
                if t["name"] not in self.ext:
                    raise ValueError("unknown name " + t["name"])
                return ("x", t["name"])
            return ("bc" if kind[0] == "channel" else "bf", kind[1])
        if k == "end":
            return ("be", env[("name", t["name"])][1], "+" if t["pole"] == "send" else "-")
        if k == "set":
            return self.make_set([self.term(e, env) for e in t["elements"]])
        if k == "tuple":
            parts = t.get("elements", t.get("args"))
            return ("k", "tup", tuple([self.term(a, env) for a in parts]))
        if k == "ascription":
            return self.term(t["of"], env)
        raise ValueError("term " + str(k))

    def capability(self, w, env):
        if w["capability"] == "future":
            return ("bw", env[("name", w["name"])][1])
        return ("y", env[("var", w["name"])])

    def actual(self, e, env):
        return self.capability(e, env) if "capability" in e else self.term(e, env)

    # -- goals

    def bind(self, env, name):
        i = next(self.ids)
        return i, {**env, ("var", name): i}

    def query(self, q, env):
        return q["predicate"], tuple([self.term(a, env) for a in q["args"]])

    def goal(self, steps, env):
        out = []
        for g in steps:
            k = g["goal"]
            if k == "unify":
                out.append(("unify", self.term(g["left"], env), self.term(g["right"], env)))
            elif k == "call" or k == "not":
                out.append((k,) + self.query(g["query"], env))
            elif k == "exists":
                i, env = self.bind(env, g["variable"])
                out.append(("ex", i))
            elif k == "aggregate":
                inner, zs = env, []
                for z in g["tuple"]:
                    i, inner = self.bind(inner, z["variable"])
                    zs.append(i)
                out.append(("agg", g["aggregate"], self.term(g["destination"], env), tuple(zs))
                           + self.query(g["query"], inner))
            else:
                raise ValueError("goal " + str(k))
        return tuple(out)

    def parameters(self, names):
        env, ps = {}, []
        for n in names:
            i, env = self.bind(env, n)
            ps.append(i)
        return tuple(ps), env

    def pure_clause(self, c):
        ps, env = self.parameters(c["parameters"])
        return ps, self.goal(c["body"], env)

    def row_clauses(self, t):
        """Tab: a set of rows, one clause for each, in the canonical order of the rows (1.6)."""
        rows = {tuple([self.term(a, {}) for a in row]) for row in t["rows"]}
        out = []
        for row in sorted(rows, key=lambda r: tuple([self.order(v) for v in r])):
            ps = tuple([next(self.ids) for _ in row])
            out.append((ps, tuple([("unify", ("v", i), a) for i, a in zip(ps, row)])))
        return out

    # -- processes

    def procedure_clause(self, c):
        ps, env = self.parameters(c["parameters"])
        return ps, self.process(c["body"], env)

    def process(self, p, env):
        out = []
        while True:
            k = p["process"]
            if k == "0":
                return tuple(out)
            if k == "act":
                item, env = self.action(p["act"], env)
                out.append(item)
                p = p["then"]
            elif k == "exists":
                i, env = self.bind(env, p["variable"])
                out.append(("ex", i))
                p = p["in"]
            elif k == "new channel":
                i = next(self.ids)
                env = {**env, ("name", p["name"]): ("channel", i)}
                out.append(("newc", i, int(p["capacity"])))
                p = p["in"]
            elif k == "new future":
                i = next(self.ids)
                env = {**env, ("name", p["name"]): ("future", i)}
                out.append(("newf", i))
                p = p["in"]
            elif k == "if":
                out.append(("if",) + self.query(p["query"], env)
                           + (self.process(p["then"], env), self.process(p["else"], env)))
                return tuple(out)
            elif k == "on":
                x, ys, inner = self.receive(p, env)
                out.append(("on", self.term(p["channel"], env), x, ys,
                            self.process(p["then"], inner), self.process(p["else"], env)))
                return tuple(out)
            elif k == "par":
                out.append(("par", self.process(p["left"], env), self.process(p["right"], env)))
                return tuple(out)
            else:
                raise ValueError("process " + str(k))

    def receive(self, a, env):
        x, env = self.bind(env, a["variable"])
        ys = []
        for y in a.get("promises", []):
            i, env = self.bind(env, y)
            ys.append(i)
        return x, tuple(ys), env

    def action(self, a, env):
        k = a["action"]
        if k == "send":
            return ("send", self.term(a["channel"], env), self.term(a["value"], env),
                    tuple([self.capability(w, env) for w in a.get("capabilities", [])])), env
        if k == "receive":
            x, ys, inner = self.receive(a, env)
            return ("recv", self.term(a["channel"], env), x, ys), inner
        if k == "unify":
            return ("unify", self.term(a["left"], env), self.term(a["right"], env)), env
        if k == "resolve":
            return ("bind", self.capability(a["promise"], env), self.term(a["value"], env)), env
        if k == "wait":
            x, inner = self.bind(env, a["variable"])
            return ("wait", self.term(a["future"], env), x), inner
        if k == "call" or k == "spawn":
            es = tuple([self.actual(e, env) for e in a["args"]])
            return ("proc" if k == "call" else "spawn", a["procedure"], es), env
        if k == "group":
            es = tuple([self.actual(e, env) for e in a["args"]])
            return ("group", self.capability(a["outcome"], env), a["procedure"], es), env
        if k == "once":
            return ("once",) + self.query(a["query"], env), env
        if k == "all":
            return ("all", a["form"], self.term(a["destination"], env),
                    self.term(a["template"], env)) + self.query(a["query"], env), env
        raise ValueError("action " + str(k))

    # -- the canonical order (1.2) and set values (1.3)

    def order(self, v):
        """A key for the canonical order.  Only values of one type are ever compared."""
        tag = v[0]
        if tag == "n":
            return value_of(v)
        if tag == "s":
            return v[1]             # Python compares strings by their scalar values
        if tag == "k":
            if v[1] == "tup":
                return tuple([self.order(a) for a in v[2]])
            return (self.rank[v[1]],) + tuple([self.order(a) for a in v[2]])
        if tag == "set":
            return tuple([self.order(a) for a in v[1]])
        raise ValueError("no canonical order for " + str(v))

    def make_set(self, values):
        return ("set", tuple(sorted(set(values), key=self.order)))

    # -- reading an input at the type of its channel (1.2; 3.2, environment contract)

    def read_input(self, t, ty):
        """The value, or None if the text is not a value of the type."""
        k = t["term"]
        if k == "ascription":
            return self.read_input(t["of"], ty)
        want = ty["type"]
        integer = r"-?(0|[1-9][0-9]*)"
        if want == "int" or want == "rat":
            if k == "int" and re.fullmatch(integer, str(t["value"])):
                return number(Fraction(t["value"]))
            if want == "rat" and k == "rat" and \
                    re.fullmatch(integer + r"(/[1-9][0-9]*)?", str(t["value"])):
                return number(Fraction(t["value"]))
            return None
        if want == "string":
            return ("s", t["value"]) if k == "string" else None
        if want == "set":
            if k != "set":
                return None
            vs = [self.read_input(e, ty["of"]) for e in t["elements"]]
            return None if None in vs else self.make_set(vs)
        if want == "data":
            if k != "con":
                return None
            sig = self.constructor(ty, t["name"])
            if sig is None or len(sig) != len(t["args"]):
                return None
            vs = [self.read_input(a, s) for a, s in zip(t["args"], sig)]
            return None if None in vs else ("k", t["name"], tuple(vs))
        return None

    def constructor(self, ty, g):
        """The argument types of g at the instance ty of its data type, or None."""
        name, args = ty["name"], ty.get("args", [])
        if name in ("std::error", "std::outcome"):
            error = {"type": "data", "name": "std::error", "args": []}
            known = {"std::error": {"std::fail": [], "std::poisoned": [error], "std::closed": [],
                                    "std::dropped": [], "std::aborted": []},
                     "std::outcome": {"std::done": [], "std::failed": [error]}}
            return known[name].get(g)
        if name in ("list", "option", "pair"):
            if g not in dict(PRELUDE)[name]:
                return None
            ps, sig = PRELUDE_ARGS[g]
            env = dict(zip(ps, args))
            return [ty if s == ("list", "α") else env[s] for s in sig]
        d = self.data.get(name)
        if d is None:
            return None
        env = {p["name"]: a for p, a in zip(d["parameters"], args)}

        def inst(s):
            if s["type"] == "param":
                return env[s["name"]]
            s = dict(s)
            for key in ("of", "payload"):
                if key in s:
                    s[key] = inst(s[key])
            if "args" in s:
                s["args"] = [inst(a) for a in s["args"]]
            return s
        for alt in d["alternatives"]:
            if alt["constructor"] == g:
                return [inst(s) for s in alt["args"]]
        return None


def read_text(text):
    """A value given in its written form, as a term of the neutral form.  The task does not
    say which of the two an input has, so both are read."""
    at = 0

    def blanks():
        nonlocal at
        while at < len(text) and text[at].isspace():
            at += 1

    def several(end):
        nonlocal at
        out = []
        blanks()
        while text[at] != end:
            out.append(one())
            blanks()
            if text[at] == ",":
                at += 1
                blanks()
        at += 1
        return out

    def one():
        nonlocal at
        blanks()
        if text[at] == "{":
            at += 1
            return {"term": "set", "elements": several("}")}
        if text[at] == '"':
            at, out = at + 1, []
            while text[at] != '"':
                if text[at] == "\\":
                    at += 1
                    out.append({"n": "\n", "r": "\r", "t": "\t"}.get(text[at], text[at]))
                else:
                    out.append(text[at])
                at += 1
            at += 1
            return {"term": "string", "value": "".join(out)}
        word = re.compile(r'[^\s(),{}"]+').match(text, at).group()
        at += len(word)
        if re.fullmatch("-?[0-9]+", word):
            return {"term": "int", "value": word}
        if re.fullmatch("-?[0-9]+/[0-9]+", word):
            return {"term": "rat", "value": word}
        args = []
        blanks()
        if at < len(text) and text[at] == "(":
            at += 1
            args = several(")")
        return {"term": "con", "name": word, "args": args}

    t = one()
    blanks()
    if at != len(text):
        raise ValueError("input " + text)
    return t


# The written form of values and errors (1.2, 3.1)

ESCAPES = {"\\": "\\\\", '"': '\\"', "\n": "\\n", "\r": "\\r", "\t": "\\t"}        # see NOTES.md


def show(v):
    tag = v[0]
    if tag == "n":
        return str(v[1]) if v[2] == 1 else "%d/%d" % (v[1], v[2])
    if tag == "s":
        return '"' + "".join([ESCAPES.get(c, c) for c in v[1]]) + '"'
    if tag == "k":
        return v[1] + ("(" + ",".join([show(a) for a in v[2]]) + ")" if v[2] else "")
    if tag == "set":
        return "{" + ",".join([show(a) for a in v[1]]) + "}"
    raise ValueError("no written form for " + str(v))


def show_error(e):
    return e[0] if len(e) == 1 else "poisoned(" + show_error(e[1]) + ")"


def reify(e):
    """The value of std::error for an error: written with corner brackets in 1.9."""
    return ("k", "std::" + e[0], () if len(e) == 1 else (reify(e[1]),))


FAIL, CLOSED, DROPPED, ABORTED = ("fail",), ("closed",), ("dropped",), ("aborted",)


def poisoned(e):
    return ("poisoned", e)


# ----------------------------------------------------------------------------------------
# Built-in predicates (1.8): the modes, and the completions at the values of the inputs, as
# tuples in ascending canonical order.
# ----------------------------------------------------------------------------------------

def test(b):
    return [()] if b else []


def to_list(vs):
    out = ("k", "nil", ())
    for v in reversed(vs):
        out = ("k", "cons", (v, out))
    return out


def completions(prog, b, v):
    """C_b(v)."""
    if b == "member":
        return [(x,) for x in v[0][1]]
    space, name = b.split("::")
    if space == "int" or space == "rat":
        if name == "make":
            return [(number(value_of(v[0]) / value_of(v[1])),)] if v[1][1] != 0 else []
        x = value_of(v[0])
        if name == "num":
            return [(number(x.numerator),)]
        if name == "den":
            return [(number(x.denominator),)]
        if name == "of_int":
            return [(v[0],)]
        if name == "floor":
            return [(number(x.numerator // x.denominator),)]
        y = value_of(v[1])
        if name == "add":
            return [(number(x + y),)]
        if name == "sub":
            return [(number(x - y),)]
        if name == "mul":
            return [(number(x * y),)]
        if y == 0:
            return []
        if b == "rat::div":
            return [(number(x / y),)]
        q = (x / y).numerator // (x / y).denominator            # floored
        return [(number(q if name == "div" else x - y * q),)]
    if space == "ord":
        if name == "eq":
            return test(v[0] == v[1])
        if name == "ne":
            return test(v[0] != v[1])
        x, y = prog.order(v[0]), prog.order(v[1])
        return test(x < y or (name == "le" and v[0] == v[1]))
    if space == "string":
        if name == "of_code":
            n = v[0][1]
            ok = 0 <= n <= 0x10FFFF and not 0xD800 <= n <= 0xDFFF
            return [(("s", chr(n)),)] if ok else []
        if name == "of_int":
            return [(("s", str(v[0][1])),)]
        s = v[0][1]
        if name == "length":
            return [(number(len(s)),)]
        if name == "concat":
            return [(("s", s + v[1][1]),)]
        if name == "slice":
            i, n = v[1][1], v[2][1]
            return [(("s", s[i:i + n]),)] if 0 <= i and 0 <= n and i + n <= len(s) else []
        if name == "code":
            i = v[1][1]
            return [(number(ord(s[i])),)] if 0 <= i < len(s) else []
        if name == "to_int":
            return [(number(int(s)),)] if re.fullmatch("-?[0-9]+", s) else []
    if space == "set":
        if name == "insert":
            return [(prog.make_set(v[1][1] + (v[0],)),)]
        s = v[0][1]
        if name == "union":
            return [(prog.make_set(s + v[1][1]),)]
        if name == "inter":
            return [(("set", tuple([x for x in s if x in v[1][1]])),)]
        if name == "diff":
            return [(("set", tuple([x for x in s if x not in v[1][1]])),)]
        if name == "card":
            return [(number(len(s)),)]
        if name == "min":
            return [(s[0],)] if s else []
        if name == "max":
            return [(s[-1],)] if s else []
        if name == "to_list":
            return [(to_list(s),)]
    raise ValueError("built-in " + b)


BUILTINS = {"member": "-+"}
for _b, _m in [("int::add", "++-"), ("int::sub", "++-"), ("int::mul", "++-"), ("int::div", "++-"),
               ("int::mod", "++-"), ("rat::add", "++-"), ("rat::sub", "++-"), ("rat::mul", "++-"),
               ("rat::div", "++-"), ("rat::make", "++-"), ("rat::num", "+-"), ("rat::den", "+-"),
               ("rat::of_int", "+-"), ("rat::floor", "+-"), ("ord::lt", "++"), ("ord::le", "++"),
               ("ord::eq", "++"), ("ord::ne", "++"), ("string::length", "+-"),
               ("string::concat", "++-"), ("string::slice", "+++-"), ("string::code", "++-"),
               ("string::of_code", "+-"), ("string::of_int", "+-"), ("string::to_int", "+-"),
               ("set::insert", "++-"), ("set::union", "++-"), ("set::inter", "++-"),
               ("set::diff", "++-"), ("set::card", "+-"), ("set::min", "+-"), ("set::max", "+-"),
               ("set::to_list", "+-")]:
    BUILTINS[_b] = _m


def split_modes(modes, us):
    """in(u) and out(u)."""
    return (tuple([u for u, m in zip(us, modes) if m == "+"]),
            tuple([u for u, m in zip(us, modes) if m == "-"]))


# ----------------------------------------------------------------------------------------
# Pure search (3.4).  A branch is (r, G): the instance r of the tuple of the query, and the
# goal that is left.  Each S-rule takes the branch at the top and returns those put in its
# place, in order.
# ----------------------------------------------------------------------------------------

def S_UNIFY(prog, r, G):
    _, t1, t2 = G[0]
    eta = mgu((t1,), (t2,))
    if eta is None:
        return S_FAIL(prog, r, G)
    leaf = leaf_subst(eta)
    return [(tuple([map_term(t, leaf) for t in r]), subst(G[1:], eta))]


def S_FAIL(prog, r, G):
    return []


def S_EXISTS(prog, r, G):
    return [(r, subst(G[1:], {G[0][1]: ("v", next(FRESH))}))]


def S_CALL(prog, r, G):
    _, p, us = G[0]
    out = []
    for params, body in prog.pred[p][1]:
        ys, Gi = variant(body, params)
        out.append((r, subst(thread(Gi, G[1:]), dict(zip(ys, us)))))
    return out


def S_BUILTIN(prog, r, G):
    _, b, us = G[0]
    ins, outs = split_modes(BUILTINS[b], us)
    return [(r, tuple([("unify", u, w) for u, w in zip(outs, ws)]) + G[1:])
            for ws in completions(prog, b, ins)]


def S_NOT(prog, r, G):
    _, q, us = G[0]
    for _ in reference_traversal(prog, q, us):
        return []                           # it yields an answer
    return [(r, G[1:])]                     # it is exhausted and has yielded none


def S_AGG(prog, r, G):
    _, agg, t, zs, p, us = G[0]
    S = set()
    for answer in reference_traversal(prog, p, us):
        eta = mgu(us, answer)
        S.add(tuple([eta[z] for z in zs]))
    v = aggregate(prog, agg, S)
    return [] if v is None else [(r, (("unify", t, v),) + G[1:])]


def aggregate(prog, agg, S):
    """agg(S) for a finite set of tuples; None where it is undefined."""
    if agg == "count":
        return number(len(S))
    if agg == "sum":
        return number(sum([value_of(z[0]) for z in S], Fraction(0)))
    if not S:
        return None
    return (min if agg == "min" else max)([z[0] for z in S], key=prog.order)


def search_step(prog, branch):
    """The one S-rule that applies to a branch that is not an answer."""
    CLOCK.check()
    r, G = branch
    tag = G[0][0]
    if tag == "unify":
        return S_UNIFY(prog, r, G)
    if tag == "ex":
        return S_EXISTS(prog, r, G)
    if tag == "call":
        return S_BUILTIN(prog, r, G) if G[0][1] in BUILTINS else S_CALL(prog, r, G)
    if tag == "not":
        return S_NOT(prog, r, G)
    return S_AGG(prog, r, G)


def reference_traversal(prog, p, us):
    """The answers of p(us), as instances of its tuple, in the order of D-STEP and D-YIELD.
    An infinite traversal without a further answer does not return: the clock ends it."""
    stack = [(us, (("call", p, us),))]      # the top is at the end
    while stack:
        r, G = stack.pop()
        if not G:
            yield r                                                 # D-YIELD
        else:
            stack.extend(reversed(search_step(prog, (r, G))))       # D-STEP


# ----------------------------------------------------------------------------------------
# Bulk queries (3.6): Rel(q[W]) by components of relation instances, each by iterating the
# immediate-consequence operator T_C from the empty set.
# ----------------------------------------------------------------------------------------

def ext(prog, p, V):
    """ext(p)(V), a set of tuples of constants."""
    top = (p, V)
    if top not in prog.extensions:
        for C in components(prog, top):
            if C[0] not in prog.extensions:
                I = {inst: frozenset() for inst in C}
                while True:
                    CLOCK.check()
                    J = {inst: T_C(prog, inst, I) for inst in C}
                    if J == I:
                        break
                    I = J
                prog.extensions.update(I)
    return prog.extensions[top]


def uses(prog, inst):
    """The relation instances that the clauses of q[W] use, in calls, negated calls and
    aggregates.  The relation arguments of such an atom are relation parameters."""
    q, W = inst
    modes, clauses = prog.pred[q]
    out = []
    for params, body in clauses:
        env = dict(zip(split_modes(modes, params)[0], W))
        for g in body:
            if g[0] in ("call", "not", "agg"):
                p, us = g[-2], g[-1]
                if p not in BUILTINS:
                    ins = split_modes(prog.pred[p][0], us)[0]
                    out.append((p, tuple([env[u[1]] if u[0] == "v" else u for u in ins])))
    return out


def components(prog, top):
    """The strongly connected components of Inst(p[V]), each after those it uses."""
    succ, todo = {}, [top]
    while todo:
        i = todo.pop()
        if i not in succ:
            succ[i] = uses(prog, i)
            todo.extend(succ[i])
    reach = {}
    for i in succ:
        seen, todo = set(), [i]
        while todo:
            for k in succ[todo.pop()]:
                if k not in seen:
                    seen.add(k)
                    todo.append(k)
        reach[i] = seen
    out, done = [], set()
    while len(done) < len(succ):
        for i in succ:
            if i in done:
                continue
            C = [i] + [k for k in reach[i] if k != i and i in reach[k]]
            if all(k in done or k in C for m in C for k in reach[m]):
                out.append(C)
                done.update(C)
    return out


def T_C(prog, inst, I):
    """One application of the operator for the atoms of one member of the component."""
    q, W = inst
    modes, clauses = prog.pred[q]
    found = set()
    for params, body in clauses:
        ys, G = variant(body, params)
        ins, outs = split_modes(modes, ys)
        gamma = dict(zip(ins, W))
        for s in solutions(prog, G, gamma, I):
            found.add(tuple([resolve(("v", y), s) for y in outs]))
    return frozenset(found)


def solutions(prog, G, s, I):
    """The assignments to the variables of a flat body under which every goal of it holds.
    The goals are taken from left to right; the modes (2.4) bind each variable in time."""
    if not G:
        yield s
        return
    g, rest = G[0], G[1:]
    tag = g[0]
    if tag == "ex":
        yield from solutions(prog, rest, s, I)
    elif tag == "unify":
        s1 = dict(s)
        if unify(g[1], g[2], s1):
            yield from solutions(prog, rest, s1, I)
    elif tag == "call":
        for s1 in atom(prog, g[1], g[2], s, I):
            yield from solutions(prog, rest, s1, I)
    elif tag == "not":
        for _ in atom(prog, g[1], g[2], s, I):
            return
        yield from solutions(prog, rest, s, I)
    else:
        _, agg, d, zs, p, us = g
        S = {tuple([resolve(("v", z), s1) for z in zs]) for s1 in atom(prog, p, us, s, I)}
        v = aggregate(prog, agg, S)
        if v is not None:
            s1 = dict(s)
            if unify(d, v, s1):
                yield from solutions(prog, rest, s1, I)


def atom(prog, p, us, s, I):
    """The extensions of s under which the atom p(us) holds: in I for a member of the
    component, in E for an earlier one, in [[b]] for a built-in."""
    us = [resolve(u, s) for u in us]
    if p in BUILTINS:
        ins, outs = split_modes(BUILTINS[p], us)
        rows = completions(prog, p, ins)
    else:
        ins, outs = split_modes(prog.pred[p][0], us)
        rows = I[(p, ins)] if (p, ins) in I else prog.extensions[(p, ins)]
    for row in rows:
        s1 = dict(s)
        if all([unify(u, a, s1) for u, a in zip(outs, row)]):
            yield s1


# ----------------------------------------------------------------------------------------
# States (3.1)
# ----------------------------------------------------------------------------------------

RUN = ("run",)


class State:
    """phi: future -> None | ('Some', v) | ('Err', e)
    M:     channel -> (queue, kappa, mark); a message is (v, capabilities); mark None: absent
    T:     identity -> (Proc, status, group, births); status ('run',) | ('srch', Search) |
           ('waitf', phi) | ('waitc', c) | ('blk', c); group None is the sign for no group
    G:     group -> (parent, phi, mark)
    births counts what the task has made so far.  A new channel, future, group or task is
    named by its maker and this number, so no identity is ever used twice."""
    __slots__ = ("phi", "M", "T", "G", "_reach")

    def __init__(self, phi, M, T, G):
        self.phi, self.M, self.T, self.G = phi, M, T, G
        self._reach = None

    def key(self):
        return (frozenset(self.phi.items()), frozenset(self.M.items()),
                frozenset(self.T.items()), frozenset(self.G.items()))


BIRTH = {}


def born(i, n):
    """The name of the n-th thing that the task i makes."""
    return BIRTH.setdefault((i, n), len(BIRTH) + 1)


def value_names(v):
    return collect_names(v, set())


def message_names(m):
    """Those of its value, and phi for each capability phi! in it."""
    return collect_names(m, set())


def reach(S):
    """reach(S), the least set of 3.1."""
    if S._reach is None:
        seen = set()
        todo = [n for P, _, _, _ in S.T.values() for n in P.fn]
        while todo:
            n = todo.pop()
            if n in seen:
                continue
            seen.add(n)
            kind, i = n
            if kind == "f":
                st = S.phi[i]
                if st is not None and st[0] == "Some":
                    todo.extend(value_names(st[1]))
            elif kind == "c" or kind == "-":
                for m in S.M[i][0]:
                    todo.extend(message_names(m))
        S._reach = seen
    return S._reach


def closed(S, c):
    R = reach(S)
    return ("c", c) not in R and ("+", c) not in R


def abandoned(S, c):
    R = reach(S)
    return ("c", c) not in R and ("-", c) not in R


def plainly_abandoned(S, c):
    """Neither c nor c- occurs in the state at all."""
    ends = (("c", c), ("-", c))

    def has(names):
        return ends[0] in names or ends[1] in names
    return not (any(has(P.fn) for P, _, _, _ in S.T.values())
                or any(st is not None and st[0] == "Some" and has(value_names(st[1]))
                       for st in S.phi.values())
                or any(has(message_names(m)) for q, _, _ in S.M.values() for m in q))


def chain(G, h):
    """h and every group above it."""
    while h is not None:
        yield h
        h = G[h][0]


def doomed(S, i):
    h = S.T[i][2]
    return h is not None and S.G[h][2] is not None


def settle(phi, M, T, G):
    """The state after a transition is the one the rule gives, settled (3.1)."""
    # 1. Groups end.
    if G:
        alive = set()
        for _, _, h, _ in T.values():
            alive.update(chain(G, h))
        if len(alive) < len(G):
            phi = dict(phi)
            for h, (_, f, mark) in G.items():
                if h not in alive:
                    done = ("k", "std::done", ()) if mark is None \
                        else ("k", "std::failed", (reify(mark),))
                    phi[f] = ("Some", done)
            G = {h: g for h, g in G.items() if h in alive}
    S = State(phi, M, T, G)
    # 2. Abandoned mailboxes are emptied.
    full = [c for c, (q, _, _) in M.items() if q and abandoned(S, c)]
    if full:
        phi, M = dict(phi), dict(M)
        for c in full:
            q, kappa, mark = M[c]
            M[c] = ((), kappa, mark)
            for _, ws in q:
                for w in ws:
                    phi[w[1]] = ("Err", DROPPED)
        S = State(phi, M, T, G)
    return S


def rewrite(S, i, items, status=RUN, births=0, phi=None, M=None, more=(), G=None):
    """The transition that rewrites the task i, adds the tasks `more`, and settles."""
    _, _, h, n = S.T[i]
    T = dict(S.T)
    T[i] = (items if isinstance(items, Proc) else Proc.of(items), status, h, n + births)
    T.update(more)
    return settle(S.phi if phi is None else phi, S.M if M is None else M, T,
                  S.G if G is None else G)


def status_of(S, i):
    return S.T[i][1][0]


def head(S, i):
    """The first item of a task in status run, or None for 0."""
    items = S.T[i][0].items
    return items[0] if items else None


# ----------------------------------------------------------------------------------------
# Structural and effect rules (3.3)
# ----------------------------------------------------------------------------------------

def R_END(prog, S, i):
    if S.T[i][0].items:
        return []
    T = dict(S.T)
    del T[i]
    return [(None, settle(S.phi, S.M, T, S.G))]


def R_PAR(prog, S, i):
    it = head(S, i)
    if it is None or it[0] != "par":
        return []
    _, _, h, n = S.T[i]
    T = dict(S.T)
    del T[i]
    T[born(i, n)] = (Proc.of(it[1]), RUN, h, 0)
    T[born(i, n + 1)] = (Proc.of(it[2]), RUN, h, 0)
    return [(None, settle(S.phi, S.M, T, S.G))]


def rest(S, i):
    return S.T[i][0].items[1:]


def R_NEWC(prog, S, i):
    it = head(S, i)
    if it is None or it[0] != "newc":
        return []
    c = born(i, S.T[i][3])
    return [(None, rewrite(S, i, subst(rest(S, i), {it[1]: c}), births=1,
                           M={**S.M, c: ((), it[2], None)}))]


def R_NEWF(prog, S, i):
    it = head(S, i)
    if it is None or it[0] != "newf":
        return []
    f = born(i, S.T[i][3])
    return [(None, rewrite(S, i, subst(rest(S, i), {it[1]: f}), births=1,
                           phi={**S.phi, f: None}))]


def R_EXISTS(prog, S, i):
    it = head(S, i)
    if it is None or it[0] != "ex":
        return []
    return [(None, rewrite(S, i, subst(rest(S, i), {it[1]: ("v", next(FRESH))})))]


def R_UNIFY(prog, S, i):
    it = head(S, i)
    if it is None or it[0] != "unify":
        return []
    theta = mgu((it[1],), (it[2],))
    return [] if theta is None else [(None, rewrite(S, i, subst(rest(S, i), theta)))]


def R_UNIFY_FAIL(prog, S, i):
    it = head(S, i)
    if it is None or it[0] != "unify" or mgu((it[1],), (it[2],)) is not None:
        return []
    return [R_ERROR(S, i, FAIL)]


def internal(k, poles):
    """base(k) if k is the name of a channel with a mailbox, or an end the action may use."""
    if k[0] == "c" or (k[0] == "e" and k[2] == poles):
        return k[1]
    return None


def at_send(S, i):
    it = head(S, i)
    return internal(it[1], "+") if it is not None and it[0] == "send" else None


def R_SEND(prog, S, i):
    c = at_send(S, i)
    if c is None:
        return []
    _, _, t, ws = head(S, i)
    q, kappa, mark = S.M[c]
    if not (len(q) < kappa and not plainly_abandoned(S, c) and is_ground(t)):
        return []
    return [(None, rewrite(S, i, rest(S, i), M={**S.M, c: (q + ((t, ws),), kappa, mark)}))]


def R_SEND_BLK(prog, S, i):
    c = at_send(S, i)
    if c is None or len(S.M[c][0]) != S.M[c][1] or abandoned(S, c):
        return []
    return [(None, rewrite(S, i, S.T[i][0], ("blk", c)))]


def R_SEND_GONE(prog, S, i):
    c = at_send(S, i)
    if c is None or not abandoned(S, c):
        return []
    return [R_ERROR(S, i, CLOSED)]


def R_OUT(prog, S, i):
    it = head(S, i)
    if it is None or it[0] != "send" or it[1][0] != "x" or not is_ground(it[2]):
        return []
    return [(it[1][1] + "!" + show(it[2]), rewrite(S, i, rest(S, i)))]


def at_receive(S, i, form):
    it = head(S, i)
    return internal(it[1], "-") if it is not None and it[0] == form else None


def received(S, c):
    """The first message of c and the mailboxes without it."""
    q, kappa, mark = S.M[c]
    return q[0], {**S.M, c: (q[1:], kappa, mark)}


def binding(x, ys, m):
    s = {x: m[0]}
    s.update(zip(ys, m[1]))
    return s


def R_RECV(prog, S, i):
    c = at_receive(S, i, "recv")
    if c is None or not S.M[c][0]:
        return []
    _, _, x, ys = head(S, i)
    m, M = received(S, c)
    return [(None, rewrite(S, i, subst(rest(S, i), binding(x, ys, m)), M=M))]


def R_RECV_EMPTY(prog, S, i, form="recv"):
    c = at_receive(S, i, form)
    if c is None or S.M[c][0] or closed(S, c):
        return []
    return [(None, rewrite(S, i, S.T[i][0], ("waitc", c)))]


def R_RECV_END(prog, S, i):
    c = at_receive(S, i, "recv")
    if c is None or S.M[c][0] or not closed(S, c):
        return []
    mark = S.M[c][2]
    return [R_ERROR(S, i, CLOSED if mark is None else poisoned(mark))]


def R_ON_RECV(prog, S, i):
    c = at_receive(S, i, "on")
    if c is None or not S.M[c][0]:
        return []
    _, _, x, ys, P, _ = head(S, i)
    m, M = received(S, c)
    return [(None, rewrite(S, i, subst(P, binding(x, ys, m)), M=M))]


def R_ON_EMPTY(prog, S, i):
    return R_RECV_EMPTY(prog, S, i, "on")


def R_ON_END(prog, S, i):
    c = at_receive(S, i, "on")
    if c is None or S.M[c][0] or not closed(S, c) or S.M[c][2] is not None:
        return []
    return [(None, rewrite(S, i, head(S, i)[5]))]


def R_ON_ERR(prog, S, i):
    c = at_receive(S, i, "on")
    if c is None or S.M[c][0] or not closed(S, c) or S.M[c][2] is None:
        return []
    return [R_ERROR(S, i, poisoned(S.M[c][2]))]


def R_IN(prog, S, i, c, v):
    """One instance for a value v of the environment on the channel c of Ext."""
    it = head(S, i)
    if it is None or it[0] != "recv" or it[1] != ("x", c):
        return []
    return [(c + "?" + show(v), rewrite(S, i, subst(rest(S, i), {it[2]: v})))]


def R_ON_IN(prog, S, i, c, v):
    it = head(S, i)
    if it is None or it[0] != "on" or it[1] != ("x", c):
        return []
    return [(c + "?" + show(v), rewrite(S, i, subst(it[4], {it[2]: v})))]


def R_BIND(prog, S, i):
    it = head(S, i)
    if it is None or it[0] != "bind" or S.phi[it[1][1]] is not None or not is_ground(it[2]):
        return []
    return [(None, rewrite(S, i, rest(S, i), phi={**S.phi, it[1][1]: ("Some", it[2])}))]


def at_wait(S, i):
    it = head(S, i)
    return it[1][1] if it is not None and it[0] == "wait" else None


def R_WAIT_READY(prog, S, i):
    f = at_wait(S, i)
    if f is None or S.phi[f] is None or S.phi[f][0] != "Some":
        return []
    return [(None, rewrite(S, i, subst(rest(S, i), {head(S, i)[2]: S.phi[f][1]})))]


def R_WAIT_ERR(prog, S, i):
    f = at_wait(S, i)
    if f is None or S.phi[f] is None or S.phi[f][0] != "Err":
        return []
    return [R_ERROR(S, i, poisoned(S.phi[f][1]))]


def R_WAIT_SUSP(prog, S, i):
    f = at_wait(S, i)
    if f is None or S.phi[f] is not None:
        return []
    return [(None, rewrite(S, i, S.T[i][0], ("waitf", f)))]


def R_WAKE(prog, S, i):
    P, (s, r), _, _ = S.T[i]
    if s == "waitf":
        guard = S.phi[r] is not None
    elif s == "waitc":
        guard = bool(S.M[r][0]) or closed(S, r)
    else:
        guard = len(S.M[r][0]) < S.M[r][1] or abandoned(S, r)
    return [(None, rewrite(S, i, P))] if guard or doomed(S, i) else []


def R_PROC(prog, S, i):
    it = head(S, i)
    if it is None or it[0] != "proc":
        return []
    params, body = prog.proc[it[1]]
    ys, B = variant(body, params)
    return [(None, rewrite(S, i, subst(thread(B, rest(S, i)), dict(zip(ys, it[2])))))]


def R_SPAWN(prog, S, i):
    it = head(S, i)
    if it is None or it[0] != "spawn":
        return []
    _, _, h, n = S.T[i]
    child = (Proc.of((("proc", it[1], it[2]),)), RUN, h, 0)
    return [(None, rewrite(S, i, rest(S, i), births=1, more={born(i, n): child}))]


def R_GROUP(prog, S, i):
    it = head(S, i)
    if it is None or it[0] != "group":
        return []
    _, _, h, n = S.T[i]
    new = born(i, n)
    child = (Proc.of((("proc", it[2], it[3]),)), RUN, new, 0)
    return [(None, rewrite(S, i, rest(S, i), births=2, more={born(i, n + 1): child},
                           G={**S.G, new: (h, it[1][1], None)}))]


def remove_failed(S, i, e):
    """Phi' and M' of R-ERROR, and the tasks without i."""
    P = S.T[i][0]
    phi, M, T = dict(S.phi), dict(S.M), dict(S.T)
    for f in P.fwc:
        phi[f] = ("Err", e)
    for c, (q, kappa, mark) in S.M.items():
        if mark is None and (("c", c) in P.fn or ("+", c) in P.fn):
            M[c] = (q, kappa, e)
    del T[i]
    return phi, M, T


def R_ERROR(S, i, e):
    """The task i raises e."""
    phi, M, T = remove_failed(S, i, e)
    h = S.T[i][2]
    if h is None:
        return "err(" + show_error(e) + ")", settle(phi, M, T, S.G)
    G = {}
    for g, (parent, f, mark) in S.G.items():
        if g == h:
            mark = e
        elif mark is None and h in chain(S.G, g):
            mark = ABORTED
        G[g] = (parent, f, mark)
    return "caught(" + show_error(e) + ")", settle(phi, M, T, G)


def R_KILL(prog, S, i):
    if not doomed(S, i) or status_of(S, i) not in ("run", "srch"):
        return []
    phi, M, T = remove_failed(S, i, ABORTED)
    return [(None, settle(phi, M, T, S.G))]


# ----------------------------------------------------------------------------------------
# Queries from effectful code (3.5) and bulk queries (3.6)
# ----------------------------------------------------------------------------------------

def query_of(it):
    """The query p(us) of a form that searches, or None."""
    if it is None:
        return None
    if it[0] in ("once", "if"):
        return it[1], it[2]
    if it[0] == "all" and it[1] == "all":
        return it[4], it[5]
    return None


def R_QUERY(prog, S, i):
    q = query_of(head(S, i))
    if q is None:
        return []
    root = Search.of((Branch.of(q[1], (("call",) + q,)),), frozenset())
    return [(None, rewrite(S, i, S.T[i][0], ("srch", root)))]


def R_SEARCH(prog, S, i):
    X = S.T[i][1][1]
    if not X.stack or not X.stack[0].G:
        return []
    top = X.stack[0]
    instead = tuple([Branch.of(r, G) for r, G in search_step(prog, (top.r, top.G))])
    new = Search.of(instead + X.stack[1:], X.answers)
    return [(None, rewrite(S, i, S.T[i][0], ("srch", new)))]


def first_answer(S, i, form):
    """theta = mgu(tup(us), r) for an answer on the top of the stack, or None."""
    it, X = head(S, i), S.T[i][1][1]
    if it[0] != form or not X.stack or X.stack[0].G:
        return None
    return mgu(query_of(it)[1], X.stack[0].r)


def R_ONCE_YES(prog, S, i):
    theta = first_answer(S, i, "once")
    return [] if theta is None else [(None, rewrite(S, i, subst(rest(S, i), theta)))]


def R_ONCE_NO(prog, S, i):
    if head(S, i)[0] != "once" or S.T[i][1][1].stack:
        return []
    return [R_ERROR(S, i, FAIL)]


def R_IF_YES(prog, S, i):
    theta = first_answer(S, i, "if")
    return [] if theta is None else [(None, rewrite(S, i, subst(head(S, i)[3], theta)))]


def R_IF_NO(prog, S, i):
    if head(S, i)[0] != "if" or S.T[i][1][1].stack:
        return []
    return [(None, rewrite(S, i, head(S, i)[4]))]


def R_ALL_ANS(prog, S, i):
    eta = first_answer(S, i, "all")
    if eta is None:
        return []
    X = S.T[i][1][1]
    v = map_term(head(S, i)[3], leaf_subst(eta))
    new = Search.of(X.stack[1:], X.answers | {v})
    return [(None, rewrite(S, i, S.T[i][0], ("srch", new)))]


def R_ALL_DONE(prog, S, i):
    it, X = head(S, i), S.T[i][1][1]
    if it[0] != "all" or X.stack:
        return []
    theta = mgu((it[2],), (prog.make_set(X.answers),))
    return [] if theta is None else [(None, rewrite(S, i, subst(rest(S, i), theta)))]


def R_ALL_FAIL(prog, S, i):
    it, X = head(S, i), S.T[i][1][1]
    if it[0] != "all" or X.stack or mgu((it[2],), (prog.make_set(X.answers),)) is not None:
        return []
    return [R_ERROR(S, i, FAIL)]


def bulk(prog, S, i, form):
    """The destination d and the set A of R-TAB-ALL and R-GPU-ALL, or None."""
    it = head(S, i)
    if it is None or it[0] != "all" or it[1] != form:
        return None
    _, _, d, t, p, us = it
    ins, outs = split_modes(prog.pred[p][0], us)
    A = []
    for row in ext(prog, p, ins):
        eta = mgu(outs, row)
        if eta is not None:
            A.append(map_term(t, leaf_subst(eta)))
    return d, prog.make_set(A)


def R_TAB_ALL(prog, S, i, form="tabled all"):
    x = bulk(prog, S, i, form)
    theta = None if x is None else mgu((x[0],), (x[1],))
    return [] if theta is None else [(None, rewrite(S, i, subst(rest(S, i), theta)))]


def R_TAB_FAIL(prog, S, i, form="tabled all"):
    x = bulk(prog, S, i, form)
    if x is None or mgu((x[0],), (x[1],)) is not None:
        return []
    return [R_ERROR(S, i, FAIL)]


def R_GPU_ALL(prog, S, i):
    return R_TAB_ALL(prog, S, i, "@gpu all")


def R_GPU_FAIL(prog, S, i):
    return R_TAB_FAIL(prog, S, i, "@gpu all")


RUN_RULES = [R_END, R_PAR, R_NEWC, R_NEWF, R_EXISTS, R_UNIFY, R_UNIFY_FAIL, R_SEND, R_SEND_BLK,
             R_SEND_GONE, R_OUT, R_RECV, R_RECV_EMPTY, R_RECV_END, R_ON_RECV, R_ON_EMPTY, R_ON_END,
             R_ON_ERR, R_BIND, R_WAIT_READY, R_WAIT_ERR, R_WAIT_SUSP, R_PROC, R_SPAWN, R_GROUP,
             R_QUERY, R_TAB_ALL, R_TAB_FAIL, R_GPU_ALL, R_GPU_FAIL]
SEARCH_RULES = [R_SEARCH, R_ONCE_YES, R_ONCE_NO, R_IF_YES, R_IF_NO, R_ALL_ANS, R_ALL_DONE,
                R_ALL_FAIL]


def own_steps(prog, S, i):
    """The transitions with the actor i, without the inputs of the environment.  No rule
    applies to a doomed task but R-WAKE, if it is suspended, and then R-KILL (3.3, Groups)."""
    s = status_of(S, i)
    if s in ("waitf", "waitc", "blk"):
        return R_WAKE(prog, S, i)
    if doomed(S, i):
        return R_KILL(prog, S, i)
    return [x for rule in (RUN_RULES if s == "run" else SEARCH_RULES) for x in rule(prog, S, i)]


def input_steps(prog, S, c, v):
    return [x for i in S.T if status_of(S, i) == "run" and not doomed(S, i)
            for rule in (R_IN, R_ON_IN) for x in rule(prog, S, i, c, v)]


def receives_from_environment(S, i):
    it = head(S, i)
    return (status_of(S, i) == "run" and not doomed(S, i) and it is not None
            and it[0] in ("recv", "on") and it[1][0] == "x")


# ----------------------------------------------------------------------------------------
# States up to names.  The key below writes the whole state down with its channels, futures
# and groups numbered; so two states with one key differ in names only, whatever the
# numbering is.  The numbering tries to be the same for all states that differ in names
# only: if it misses one, a state is explored twice and nothing else happens.
# ----------------------------------------------------------------------------------------

def content(x):
    seen = {}
    return Interned.shape(abstract(x, seen)), tuple(seen)


def up_to_names(S):
    base, refs = {}, {}
    for f, st in S.phi.items():
        base[("f", f)], refs[("f", f)] = content(("future", st))
    for c, mailbox in S.M.items():
        base[("c", c)], refs[("c", c)] = content(("mailbox", mailbox))
    for h, (parent, f, mark) in S.G.items():
        base[("h", h)] = Interned.shape(("group", mark, parent is None))
        refs[("h", h)] = (("f", f),) + (() if parent is None else (("h", parent),))
    for i, (P, s, h, _) in S.T.items():
        srch = s[0] == "srch"
        base[("t", i)] = Interned.shape(("task", P.shape_id, s[0],
                                         s[1].shape_id if srch else None, h is None))
        refs[("t", i)] = P.refs + (s[1].refs if srch else ()) + (() if h is None else (("h", h),))
    back = {n: [] for n in base}
    for n, rs in refs.items():
        for k, r in enumerate(rs):
            back[r].append((n, k))

    def refine(color):
        classes = len(set(color.values()))
        while True:
            color = {n: hash((color[n], tuple([color[r] for r in refs[n]]),
                              tuple(sorted([hash((color[m], k)) for m, k in back[n]]))))
                     for n in color}
            now = len(set(color.values()))
            if now == classes:
                return color
            classes = now

    color = refine(base)
    while True:
        groups = {}
        for n, x in color.items():
            if n[0] != "t":
                groups.setdefault(x, []).append(n)
        ties = [x for x, ns in groups.items() if len(ns) > 1]
        if not ties:
            break
        n = groups[min(ties)][0]
        color = dict(color)
        color[n] = hash((color[n], "first"))
        color = refine(color)
    place = {}
    for kind in "fch":
        ns = sorted([n for n in color if n[0] == kind], key=color.get)
        for k, n in enumerate(ns):
            place[n] = k

    def line(n):
        return base[n], tuple([place[r] for r in refs[n]])
    named = tuple([tuple([line(n) for n in sorted([m for m in place if m[0] == kind],
                                                  key=place.get)]) for kind in "fch"])
    tasks = Counter([line(n) for n in base if n[0] == "t"])
    return named, frozenset(tasks.items())


# ----------------------------------------------------------------------------------------
# The environment and the exploration
# ----------------------------------------------------------------------------------------

def held(S, i):
    P = S.T[i][0]
    return P.fn, P.fwc


SILENT = frozenset((R_EXISTS, R_UNIFY, R_PROC, R_QUERY, R_SEARCH, R_ONCE_YES, R_IF_YES, R_IF_NO,
                    R_ALL_ANS, R_ALL_DONE, R_TAB_ALL, R_GPU_ALL))


def run_ahead(prog, S):
    """Only for programs too large for the full exploration (see NOTES.md): takes the steps
    of a task that read and write nothing but the task and leave the names it holds as they
    are.  Such a step commutes with every step of every other task, and a task that is killed
    before it or after it leaves the same behind; so the traces are the same."""
    for i in list(S.T):
        while i in S.T and status_of(S, i) in ("run", "srch") and not doomed(S, i):
            CLOCK.check()
            rules = RUN_RULES if status_of(S, i) == "run" else SEARCH_RULES
            steps = [(rule, x) for rule in rules for x in rule(prog, S, i)]
            if len(steps) != 1 or steps[0][0] not in SILENT:
                break
            S2 = steps[0][1][1]
            if held(S2, i) != held(S, i):
                break
            S = S2
    return S


HALT = "halt"
CHECK = None            # a test may put a function here that looks at every state


def explore(prog, inputs, full):
    """The graph of the states: for each node its edges (label or None, node), or, for a run
    that ends, (label or None, HALT)."""
    S0 = State({}, {}, {born(0, 0): (Proc.of(prog.main), RUN, None, 0)}, {})
    nodes, raw, canon, edges = [], {}, {}, []

    def node(S, k):
        if not full:
            S = run_ahead(prog, S)
        key = (S.key(), k)
        n = raw.get(key)
        if n is None:
            shape = (up_to_names(S), k)
            n = canon.get(shape)
            if n is None:
                n = canon[shape] = len(nodes)
                nodes.append((S, k))
                if CHECK:
                    CHECK(S)
            raw[key] = n
        return n

    node(S0, 0)
    n = 0
    while n < len(nodes):
        CLOCK.check()
        S, k = nodes[n]
        nodes[n] = None
        out = [(l, node(S2, k)) for i in S.T for l, S2 in own_steps(prog, S, i)]
        if not out:
            out = environment(prog, S, k, inputs, node)
        edges.append(list(dict.fromkeys(out)))
        n += 1
    return edges


def environment(prog, S, k, inputs, node):
    """No task can take a step of its own."""
    if not S.T:
        return [("✓", HALT)]                                             # R-HALT-✓
    if not any(receives_from_environment(S, i) for i in S.T):
        return [("δ", HALT)]                                             # R-HALT-δ
    while k < len(inputs):
        c, v = inputs[k]
        k += 1
        if v is not None:
            steps = input_steps(prog, S, c, v)
            if steps:
                return [(l, node(S2, k)) for l, S2 in steps]
    return [(None, HALT)]                       # it waits, and nothing more comes


def traces(edges):
    """Every sequence of visible labels from the first node to the end of a run."""
    trie, label, ended = {}, [None], set()

    def longer(p, l):
        if l is None:
            return p
        q = trie.get((p, l))
        if q is None:
            q = trie[(p, l)] = len(label)
            label.append((p, l))
        return q

    seen = [set() for _ in edges]
    seen[0].add(0)
    todo = [(0, 0)]
    steps = 0
    while todo:
        steps += 1
        if steps % 1024 == 0:
            CLOCK.check()
        n, p = todo.pop()
        for l, m in edges[n]:
            q = longer(p, l)
            if m == HALT:
                ended.add(q)
            elif q not in seen[m]:
                seen[m].add(q)
                todo.append((m, q))
    out = []
    for q in ended:
        t = []
        while q:
            q, l = label[q]
            t.append(l)
        out.append(t[::-1])
    return sorted(out)


def load(path):
    with open(path, encoding="utf-8") as f:
        j = json.load(f)
    prog = Program(j["program"])
    inputs = []
    for x in j.get("inputs", []):
        ty, v = prog.ext.get(x["channel"]), x["value"]
        if isinstance(v, str) and ty == {"type": "string"} and not v.startswith('"'):
            v = {"term": "string", "value": v}
        elif not isinstance(v, dict):
            v = read_text(str(v))
        inputs.append((x["channel"], None if ty is None else prog.read_input(v, ty)))
    return prog, inputs


FULL_SECONDS, SHORT_SECONDS = 28, 26


def answer(path):
    global CLOCK
    for full, seconds in ((True, FULL_SECONDS), (False, SHORT_SECONDS)):
        Proc.table.clear()
        Branch.table.clear()
        Search.table.clear()
        Interned.shapes.clear()
        BIRTH.clear()
        CLOCK = Clock(seconds)
        try:
            return traces(explore(*load(path), full))
        except Budget:
            pass
    return None


def main(paths):
    for path in paths:
        case = os.path.basename(path)
        if case.endswith(".json"):
            case = case[:-5]
        try:
            found = answer(path)
        except Exception as e:                                      # "could not" is an answer
            sys.stderr.write("%s: %s: %s\n" % (case, type(e).__name__, e))
            found = None
        line = json.dumps({"case": case, "traces": found}, ensure_ascii=False)
        sys.stdout.buffer.write((line + "\n").encode("utf-8"))
        sys.stdout.buffer.flush()


if __name__ == "__main__":
    main(sys.argv[1:])
