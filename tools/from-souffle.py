"""Translates a Datalog program for Soufflé (https://souffle-lang.github.io) into a StreamLog program.

    python3 from-souffle.py <program.dl> [--facts <dir>] [--out <dir>] [--sizes]

writes <dir>/<program>.kl1 and, for the relations that the program reads, the fact files as tab-separated tables
beside it (from <facts>, default: the folder of the program). It prints the command that runs the program and
writes a file for each `.output`. With --sizes the program prints the number of rows of these relations instead.

Translated: numbers and symbols and types made from them; rules with several heads and with `;`; negation; comparisons;
arithmetic on numbers; cat, strlen, to_number, to_string, min and max of two; count, sum, min and max over a body;
.input and .output of files; .printsize. Everything else is named with its line, and nothing is written: float,
records, algebraic types, components, functors of one's own, eqrel, subsumption, choice domains, macros.

Two differences remain. Numbers have no size limit here, and Soufflé's wrap around at 32 or 64 bits. `/` and `%`
round towards zero there and down here, which differs if one operand is negative; the program says so in a comment.
"""

import itertools
import os
import re
import sys

TOKEN = re.compile(r"""(?P<space>\s+|//[^\n]*|/\*.*?\*/)|(?P<string>"(?:\\.|[^"\\])*")|(?P<float>\d+\.\d+)|(?P<number>0[xX][0-9a-fA-F]+|0b[01]+|\d+u?)
    |(?P<directive>\.[a-z_]+\b)|(?P<name>[A-Za-z_?][A-Za-z0-9_?]*)|(?P<op>:-|<=|>=|!=|<:|[-+*/%^(){}\[\],.;:!=<>|$@&~])""", re.X | re.S)
FLIP = {"=": "!=", "!=": "=", "<": ">=", ">=": "<", ">": "<=", "<=": ">"}
OPS = {"!=": "\\==", "<=": "=<", "=": "=="}
RESERVED = set("""all once if then else not on new spawn group tabled gpu exists true false nil cons pair list set none some option row
    main div mod wait data type table pred proc ext fut ch rcv snd prom int rat string end from count sum min max member rows counted sizes rows_of show_sizes""".split())


class Unsupported(Exception):
    pass


def refuse(line, what):
    raise Unsupported(f"line {line}: {what}")


class Parser:
    def __init__(self, text):
        self.toks, line, at = [], 1, 0
        while at < len(text):
            m = TOKEN.match(text, at)
            if not m:
                refuse(line, f"cannot read `{text[at:at + 12].splitlines()[0]}`" + (" (run the C preprocessor first)" if text[at] == "#" else ""))
            if m.lastgroup != "space":
                self.toks.append((m.lastgroup, m[0], line))
            line += m[0].count("\n")
            at = m.end()
        self.toks.append(("end", "the end of the file", line))
        self.i = 0
        self.types = {"number": "int", "unsigned": "int", "symbol": "string"}
        self.rel, self.inputs, self.shown, self.clauses, self.warn = {}, {}, {}, [], []
        t = [x[1] for x in self.toks] + ["", "", ""]
        self.later = {t[i + 1]: (t[i + 2], t[i + 3]) for i, x in enumerate(self.toks) if x[1] == ".type"}

    def peek(self, k=0):
        return self.toks[min(self.i + k, len(self.toks) - 1)][1]

    def kind(self):
        return self.toks[self.i][0]

    def line(self):
        return self.toks[self.i][2]

    def take(self, want=None):
        t = self.toks[self.i]
        if want is not None and t[1] != want:
            refuse(t[2], f"expected `{want}` and found `{t[1]}`")
        self.i += 1
        return t[1]

    def accept(self, want):
        if self.peek() == want and self.kind() != "string":
            self.i += 1
            return True
        return False

    def name(self):
        if self.kind() != "name":
            refuse(self.line(), f"expected a name and found `{self.peek()}`")
        n = self.take()
        if self.peek() == "." and self.toks[self.i + 1][0] == "name" and self.toks[self.i + 1][2] == self.line():
            refuse(self.line(), "names of components")
        return n

    def program(self):
        while self.kind() != "end":
            if self.kind() == "directive":
                self.directive()
            else:
                self.clause()
        return self

    def base(self, name, line):
        if name == "float":
            refuse(line, "the type float")
        if name not in self.types and name in self.later:
            op, what = self.later.pop(name)
            if what in ("[", "{") or op not in ("<:", "=") or self.peek() == "|":
                refuse(line, "records and algebraic types")
            self.types[name] = self.base(what, line)
        if name not in self.types:
            refuse(line, f"the type {name}, which is not declared before its use")
        return self.types[name]

    def directive(self):
        line, d = self.line(), self.take()
        if d in (".type", ".number_type", ".symbol_type"):
            n = self.name()
            if d != ".type":
                self.types[n] = "int" if d == ".number_type" else "string"
            elif self.accept("<:") or self.accept("="):
                if self.peek() in ("[", "{"):
                    refuse(line, "records and algebraic types")
                bases = {self.base(self.name(), line)}
                while self.accept("|"):
                    bases.add(self.base(self.name(), line))
                if self.peek() == "{" or len(bases) != 1:
                    refuse(line, "algebraic types and unions of numbers and symbols")
                self.types[n] = bases.pop()
            else:
                self.types[n] = "string"
        elif d == ".decl":
            names = [self.name()]
            while self.accept(","):
                names.append(self.name())
            self.take("(")
            cols = []
            while not self.accept(")"):
                self.name()
                self.take(":")
                cols.append(self.base(self.name(), line))
                self.accept(",")
            while self.kind() == "name" and self.peek() in ("btree", "brie", "inline", "no_inline", "magic", "no_magic", "override", "overridable", "btree_delete", "eqrel", "input", "output", "printsize"):
                q = self.take()
                if q in ("eqrel", "btree_delete"):
                    refuse(line, f"relations declared {q}")
                for n in names:
                    if q == "input":
                        self.inputs[n] = {}
                    elif q in ("output", "printsize"):
                        self.shown[n] = q
            if self.peek() == "choice-domain" or self.peek() == "choice":
                refuse(line, "choice domains")
            for n in names:
                if n in self.rel:
                    refuse(line, f"a second declaration of {n}")
                self.rel[n] = cols
        elif d in (".input", ".output", ".printsize"):
            names = [self.name()]
            while self.accept(","):
                names.append(self.name())
            par = {}
            if self.accept("("):
                while not self.accept(")"):
                    k = self.name()
                    self.take("=")
                    v = self.take()
                    par[k] = self.text(v) if v.startswith('"') else v
                    self.accept(",")
            if d != ".printsize" and par.get("IO", "file") not in ("file", "stdout") or par.get("compress") == "true":
                refuse(line, f"{d} with IO={par.get('IO')}")
            for k in ("columns", "rfc4180", "headers"):
                if d == ".input" and k in par and par[k] != "false":
                    refuse(line, f"{d} with {k}")
            for n in names:
                if n not in self.rel:
                    refuse(line, f"{d} of {n}, which is not declared before")
                if d == ".input":
                    self.inputs[n] = par
                else:
                    self.shown.setdefault(n, d[1:])
        elif d == ".pragma":
            while self.kind() == "string":
                self.take()
            self.warn.append(f"line {line}: .pragma is left out")
        else:
            refuse(line, f"the directive {d}")

    @staticmethod
    def text(lit):
        return re.sub(r"\\(.)", lambda m: {"n": "\n", "t": "\t", "r": "\r"}.get(m[1], m[1]), lit[1:-1])

    def clause(self):
        line, heads = self.line(), [self.atom()]
        while self.accept(","):
            heads.append(self.atom())
        if self.peek() == "<=":
            refuse(line, "subsumption")
        bodies = self.disjunction() if self.accept(":-") else [[]]
        self.take(".")
        if self.peek() == ".plan":
            while self.kind() != "end" and self.toks[self.i][2] == self.toks[self.i - 1][2]:
                self.take()
        for h, b in itertools.product(heads, bodies):
            self.clauses.append((line, h, b))

    def atom(self):
        line, n = self.line(), self.name()
        if n not in self.rel and self.peek() == "(":
            refuse(line, f"{n}, which is not declared before its use")
        self.take("(")
        args = []
        while not self.accept(")"):
            args.append(self.expr())
            self.accept(",")
        if len(args) != len(self.rel[n]):
            refuse(line, f"{n} with {len(args)} arguments")
        return ("atom", n, args)

    def disjunction(self):
        out = self.conjunction()
        while self.accept(";"):
            out = out + self.conjunction()
        return out

    def conjunction(self):
        out = self.literal()
        while self.accept(","):
            right = self.literal()
            out = [a + b for a in out for b in right]
        return out

    def literal(self):
        line = self.line()
        if self.accept("!"):
            inner = self.literal()
            if len(inner) != 1 or len(inner[0]) != 1:
                refuse(line, "a negation of more than one atom")
            l = inner[0][0]
            return [[("not", l) if l[0] == "atom" else l[1] if l[0] == "not" else ("cmp", FLIP[l[1]], l[2], l[3])]]
        if self.kind() == "name" and self.peek(1) == "(" and self.peek() in self.rel:
            return [[self.atom()]]
        if self.peek() in ("true", "false") and self.peek(1) in (",", ".", ")", ";", "}"):
            return [[]] if self.take() == "true" else []
        if self.kind() == "name" and self.peek() in ("match", "contains") and self.peek(1) == "(":
            refuse(line, f"the constraint {self.peek()}")
        at = self.i
        if self.peek() == "(":
            try:
                self.expr()
                if self.peek() not in FLIP:
                    raise Unsupported
                self.i = at
            except Unsupported:
                self.i = at
                self.take("(")
                out = self.disjunction()
                self.take(")")
                return out
        a = self.expr()
        if self.peek() not in FLIP:
            refuse(line, f"`{self.peek()}` after an expression" if a[0] != "call" else f"{a[1]}, which is not declared")
        op = self.take()
        return [[("cmp", op, a, self.expr())]]

    def expr(self, level=0):
        if level == 3:
            return self.primary()
        a = self.expr(level + 1)
        ops = (("+", "-"), ("*", "/", "%"), ("^",))[level]
        while self.peek() in ops and self.kind() == "op":
            line, op = self.line(), self.take()
            if op == "^":
                refuse(line, "powers")
            a = ("call", op, [a, self.expr(level + 1)], line)
        if self.kind() == "name" and self.peek() in ("band", "bor", "bxor", "bnot", "bshl", "bshr", "bshru", "land", "lor", "lxor", "lnot"):
            refuse(self.line(), f"the operator {self.peek()}")
        return a

    def primary(self):
        line, kind = self.line(), self.kind()
        if kind == "float":
            refuse(line, "numbers with a decimal point")
        if kind == "string":
            return ("const", "string", self.text(self.take()))
        if kind == "number":
            return ("const", "int", int(self.take().rstrip("u"), 0))
        if self.accept("-"):
            a = self.primary()
            return ("const", "int", -a[2]) if a[0] == "const" else ("call", "-", [("const", "int", 0), a], line)
        if self.accept("("):
            a = self.expr()
            self.take(")")
            return a
        if self.peek() in ("[", "$", "@"):
            refuse(line, {"[": "records", "$": "`$`", "@": "functors of one's own"}[self.peek()])
        if self.peek() == "as":
            refuse(line, "`as`")
        n = self.name()
        if n in ("count", "sum", "min", "max", "mean", "range") and self.peek() != "(":
            if n in ("mean", "range"):
                refuse(line, f"the aggregate {n}")
            what = None if self.peek() == ":" else self.expr()
            self.take(":")
            if self.accept("{"):
                bodies = self.disjunction()
                self.take("}")
            else:
                bodies = [[self.atom()]]
            return ("aggregate", n, what, bodies, line)
        if self.accept("("):
            args = []
            while not self.accept(")"):
                args.append(self.expr())
                self.accept(",")
            if n not in ("cat", "strlen", "to_number", "to_string", "min", "max") or (n in ("min", "max") and len(args) != 2):
                refuse(line, f"{n}, which is neither a relation declared before nor a function that is translated")
            return ("call", n, args, line)
        return ("var", n)


class Writer:
    def __init__(self, p, sizes):
        self.p, self.sizes, self.fresh, self.extra = p, sizes, itertools.count(1), []
        self.names, self.aux, taken = {}, set(), set(RESERVED)
        for n in p.rel:
            low = re.sub(r"[^A-Za-z0-9_]", "_", n)
            low = low[0].lower() + low[1:] if low[0].isalpha() else "r" + low
            while low in taken:
                low += "_"
            taken.add(low)
            self.names[n] = low
        self.taken = taken

    def new_name(self, stem):
        while stem in self.taken:
            stem += "_"
        self.taken.add(stem)
        return stem

    # One clause. Atoms bind their variables; comparisons, computations and negated atoms go where their variables are known.
    def clause(self, line, head, body, name=None):
        types, todo, extra = {}, [], []

        def flat(e, lits):
            """The expression as a variable or a constant; what it computes goes into lits."""
            if e[0] in ("var", "const"):
                return e
            v = ("var", f"?{next(self.fresh)}")
            if e[0] == "aggregate":
                lits.append(("aggregate", v, e))
            else:
                lits.append(("compute", v, e[1], [flat(a, lits) for a in e[2]], e[3]))
            return v

        def atom(a, lits):
            return ("atom", a[1], [flat(x, lits) for x in a[2]])

        for l in body:
            if l[0] == "atom":
                late = []
                a = atom(l, late)
                todo += [a] + late
            elif l[0] == "not":
                late = []
                a = atom(l[1], late)
                todo += late + [("not", a)]
            else:
                late = []
                x, y = flat(l[2], late), flat(l[3], late)
                todo += late + [("cmp", l[1], x, y)]
        late = []
        h = atom(head, late)
        todo += late

        def note(v, t):
            if v[0] == "var" and v[1] != "_":
                types.setdefault(v[1], t)

        for _ in range(3):
            for l in todo:
                if l[0] == "atom" or l[0] == "not":
                    a = l if l[0] == "atom" else l[1]
                    for x, t in zip(a[2], self.p.rel[a[1]]):
                        note(x, t)
                elif l[0] == "compute":
                    note(l[1], "string" if l[2] in ("cat", "to_string") else "int")
                    for x in l[3]:
                        note(x, "string" if l[2] in ("cat", "strlen", "to_number") else "int")
                elif l[0] == "aggregate":
                    note(l[1], "int")
                elif l[0] == "cmp":
                    for x, y in ((l[2], l[3]), (l[3], l[2])):
                        t = x[1] if x[0] == "const" else types.get(x[1])
                        if t:
                            note(y, t)

        bound, out, done = set(), [], []
        var = {}

        def show(e):
            if e[0] == "const":
                return self.const(e)
            if e[1] == "_":
                return "_"
            if e[1] not in var:
                v = "T" + e[1][1:] if e[1][0] == "?" and e[1][1:].isdigit() else re.sub(r"[^A-Za-z0-9_]", "", e[1])
                v = v[0].upper() + v[1:] if v and v[0].isalpha() else "V" + v
                while v in var.values():
                    v += "_"
                var[e[1]] = v
            return var[e[1]]

        def known(e):
            return e[0] == "const" or e[1] in bound

        outer = {x[1] for l in todo if l[0] in ("atom", "cmp", "compute") for x in (l[2] if l[0] == "atom" else l[2:] if l[0] == "cmp" else l[3]) if x[0] == "var"}
        outer |= {x[1] for x in h[2] if x[0] == "var"}

        def step(l):
            """The text of the literal if it can stand here, else None."""
            if l[0] == "atom":
                args, tests = [], []
                for x in l[2]:
                    if x[0] == "var" and x[1][0] == "?" and x[1][1:].isdigit() and x[1] not in bound:      # computed: compare afterwards
                        c = ("var", f"?{next(self.fresh)}")
                        tests.append((x, c))
                        args.append(c)
                        bound.add(c[1])
                    else:
                        args.append(x)
                        if x[0] == "var":
                            bound.add(x[1])
                todo[:] = todo + [("cmp", "=", a, b) for a, b in tests]
                return f"{self.names[l[1]]}({', '.join(map(show, args)) or '_'})"
            if l[0] == "not":
                if not all(known(x) or x[1] == "_" for x in l[1][2]):
                    return None
                a = l[1]
                if any(x[1] == "_" for x in a[2] if x[0] == "var"):
                    cols = [i for i, x in enumerate(a[2]) if x != ("var", "_")]
                    aux = self.new_name(f"{self.names[a[1]]}_any")
                    ts = [self.p.rel[a[1]][i] for i in cols] or ["int"]
                    vs = [f"X{i}" if i in cols else "_" for i in range(len(a[2]))]
                    extra.append(f":- pred {aux}({', '.join('-' + t for t in ts)}).\n{aux}({', '.join(vs[i] for i in cols) or '0'}) :- {self.names[a[1]]}({', '.join(vs)}).")
                    return f"not {aux}({', '.join(show(a[2][i]) for i in cols) or '0'})"
                return f"not {self.names[a[1]]}({', '.join(map(show, a[2])) or '0'})"
            if l[0] == "cmp":
                _, op, x, y = l
                if known(x) and known(y):
                    if op in ("<", "<=", ">", ">=") and "string" in (types.get(x[1]) if x[0] == "var" else x[1], types.get(y[1]) if y[0] == "var" else y[1]):
                        refuse(line, "an order of symbols")
                    return f"{show(x)} {OPS.get(op, op)} {show(y)}"
                if op == "=" and (known(x) or known(y)):
                    x, y = (y, x) if known(x) else (x, y)
                    if x[1] == "_":
                        return ""
                    bound.add(x[1])
                    return f"{show(x)} = {show(y)}"
                return None
            if l[0] == "compute":
                _, v, f, args, at = l
                if not all(map(known, args)):
                    return None
                bound.add(v[1])
                a = [show(x) for x in args]
                if f in ("/", "%"):
                    self.p.warn.append(f"line {at}: `{f}` rounds down here and towards zero in Soufflé: the same unless an operand is negative")
                if f in ("+", "-", "*", "/", "%"):
                    return f"{show(v)} = {a[0]} {({'/': 'div', '%': 'mod'}).get(f, f)} {a[1] if not a[1].startswith('-') else '(' + a[1] + ')'}"
                if f == "cat":
                    text, have = [], a[0]
                    for i, b in enumerate(a[1:]):
                        to = show(v) if i == len(a) - 2 else show(("var", f"?{next(self.fresh)}"))
                        text.append(f"string::concat({have}, {b}, {to})")
                        have = to
                    return ", ".join(text) if text else f"{show(v)} = {a[0]}"
                return {"strlen": "string::length", "to_number": "string::to_int", "to_string": "string::of_int"}[f] + f"({a[0]}, {show(v)})"
            if l[0] == "aggregate":
                _, v, (_, f, what, bodies, at) = l
                inner = set()

                def walk(e):
                    if e[0] == "var":
                        inner.add(e[1])
                    elif e[0] == "call":
                        for x in e[2]:
                            walk(x)
                    elif e[0] == "aggregate":
                        refuse(at, "an aggregate inside another")

                for b in bodies:
                    for x in b:
                        for e in (x[2] if x[0] == "atom" else x[1][2] if x[0] == "not" else x[2:]):
                            walk(e)
                group = sorted(x for x in inner & outer if x != "_")
                if not all(x in bound for x in group):
                    return None
                local = sorted(x for x in inner - outer if x != "_")
                aux = self.new_name(f"{f}_{next(self.fresh)}")
                cols = [("var", x) for x in group + local]
                bodies = [[self.named(x) for x in b] for b in bodies]
                for b in bodies:
                    have = {e[1] for x in b if x[0] == "atom" for e in x[2] if e[0] == "var"}
                    for g in group:
                        if g not in have:       # used in a comparison only: its values come from the rule around it
                            for k in body:
                                if k[0] == "atom" and ("var", g) in k[2]:
                                    b.insert(0, ("atom", k[1], [e if e == ("var", g) or e[0] == "const" else ("var", "_") for e in k[2]]))
                                    break
                wild = sorted({e[1] for b in bodies for x in b if x[0] == "atom" for e in x[2] if e[0] == "var" and e[1].startswith("?w")})
                if wild and len(bodies) > 1:
                    refuse(at, "`_` in an aggregate over several alternatives")
                value = [what] if what is not None else []
                head = value + cols + [("var", x) for x in wild]
                sig = self.aux_types(head, bodies, types, at)
                self.p.rel[aux] = sig
                self.names[aux] = aux
                self.aux.add(aux)
                extra.append(f":- pred {aux}({', '.join('-' + t for t in sig)}).")
                for b in bodies:
                    extra.append(self.clause(at, ("atom", aux, head), b))
                bound.add(v[1])
                tup = [f"C{i}" for i in range(len(head)) if not len(value) <= i < len(value) + len(group)]
                args = [f"C{i}" if not len(value) <= i < len(value) + len(group) else show(head[i]) for i in range(len(head))]
                return f"{show(v)} = {f}{{{', '.join(tup)} | {aux}({', '.join(args)})}}"

        while todo:
            for i, l in enumerate(todo):
                todo.pop(i)
                t = step(l)
                if t is not None:
                    if t:
                        out.append(t)
                    break
                todo.insert(i, l)
            else:
                refuse(line, "a variable that only an aggregate binds" if any(l[0] == "aggregate" for l in todo) else "a rule with a variable that no atom binds")
        for x in h[2]:
            if not known(x):
                refuse(line, f"a head with the variable {x[1]}, which nothing binds")
        text = f"{self.names[h[1]]}({', '.join(map(show, h[2])) or '0'})" + (" :- " + ", ".join(out) if out else "") + "."
        self.extra += extra
        return text

    def named(self, l):
        """`_` in an aggregate counts, so it gets a name."""
        if l[0] != "atom":
            return l
        return ("atom", l[1], [("var", f"?w{next(self.fresh)}") if e == ("var", "_") else e for e in l[2]])

    def aux_types(self, head, bodies, known, at):
        types = dict(known)
        for _ in range(3):
            for b in bodies:
                for l in b:
                    a = l if l[0] == "atom" else l[1] if l[0] == "not" else None
                    if a:
                        for x, t in zip(a[2], self.p.rel[a[1]]):
                            if x[0] == "var":
                                types.setdefault(x[1], t)
                    elif l[0] == "cmp":
                        for x, y in ((l[2], l[3]), (l[3], l[2])):
                            if x[0] == "var" and x[1] not in types:
                                t = y[1] if y[0] == "const" else types.get(y[1]) if y[0] == "var" else "string" if y[1] in ("cat", "to_string") else "int"
                                if t:
                                    types[x[1]] = t
        out = []
        for e in head:
            t = e[1] if e[0] == "const" else types.get(e[1]) if e[0] == "var" else "int"
            if t is None:
                refuse(at, f"an aggregate whose variable {e[1]} has no type")
            out.append(t)
        return out

    @staticmethod
    def const(e):
        if e[1] == "int":
            return str(e[2])
        return '"' + e[2].replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\t", "\\t").replace("\r", "\\r") + '"'

    def cases(self, line, h, b):
        """min(a, b) and max(a, b) as two clauses, one for each case."""
        def find(e):
            if e[0] == "call":
                if e[1] in ("min", "max"):
                    return e
                return next(filter(None, map(find, e[2])), None)

        def put(e, old, new):
            return new if e is old else ("call", e[1], [put(x, old, new) for x in e[2]], e[3]) if e[0] == "call" else e

        def each(l, f):
            return ("atom", l[1], [f(x) for x in l[2]]) if l[0] == "atom" else ("not", each(l[1], f)) if l[0] == "not" else (l[0], l[1], f(l[2]), f(l[3]))

        for l in [h] + b:
            for e in l[2] if l[0] == "atom" else l[1][2] if l[0] == "not" else l[2:]:
                m = find(e)
                if m:
                    x, y = m[2]
                    out = []
                    for new, op in ((x, "<=" if m[1] == "min" else ">="), (y, "<" if m[1] == "max" else ">")):
                        g = lambda e: put(e, m, new)
                        test = ("cmp", op, x, y) if new is x else ("cmp", ">" if m[1] == "min" else "<", x, y)
                        out += self.cases(line, each(h, g), [each(k, g) for k in b] + [test])
                    return out
        return [(line, h, b)]

    def computed_in_recursion(self):
        """Values may be computed outside recursion only (specification, §3.6): say it with the line."""
        p, uses = self.p, {}

        def parts(b):
            for l in b:
                if l[0] == "atom":
                    yield l[1], l[2]
                elif l[0] == "not":
                    yield l[1][1], l[1][2]
                else:
                    yield None, l[2:]

        def inside(e):
            return [r for b in e[3] for r, _ in parts(b) if r] if e[0] == "aggregate" else [r for x in e[2] for r in inside(x)] if e[0] == "call" else []

        for _, h, b in p.clauses:
            uses.setdefault(h[1], set()).update(r for q, es in parts(b) for r in ([q] if q else []) + [z for e in es for z in inside(e)])
        reach = {n: set(u) for n, u in uses.items()}
        while True:
            more = {n: u | set().union(*(reach.get(x, ()) for x in u)) for n, u in reach.items()}
            if more == reach:
                break
            reach = more
        calls = lambda e: e[0] == "call" and e[1] not in ("min", "max") or e[0] == "call" and any(map(calls, e[2]))
        for line, h, b in p.clauses:
            if h[1] in reach.get(h[1], ()):
                if any(calls(e) for _, es in parts([h] + b) for e in es):
                    refuse(line, "a value computed inside a recursion, which StreamLog's bulk rules allow only outside")
                if any(e[0] == "aggregate" and set(inside(e)) & ({h[1]} | {n for n in reach[h[1]] if h[1] in reach.get(n, ())}) for _, es in parts(b) for e in es):
                    refuse(line, "an aggregate inside a recursion")

    def program(self, source):
        p, out = self.p, []
        rules = {}
        self.computed_in_recursion()
        for line, h, b in [c for x in p.clauses for c in self.cases(*x)]:
            text = self.clause(line, h, b)
            rules.setdefault(h[1], []).append(text)
        shown = [n for n in p.rel if n in p.shown]
        kinds = {n: "size" if self.sizes else p.shown[n] for n in shown}
        declared = [n for n in p.rel if n not in self.aux]
        for n in declared:
            cols, name = p.rel[n] or ["int"], self.names[n]
            sig, vs = ", ".join("-" + t for t in cols), ", ".join(f"X{i}" for i in range(len(cols)))
            if n in p.inputs:
                table = name if n not in rules else self.new_name(name + "_file")
                out.append(f':- table {table}({sig}) from "{n}.tsv".')
                if n in rules:
                    out.append(f":- pred {name}({sig}).\n{name}({vs}) :- {table}({vs}).")
            elif n in rules:
                out.append(f":- pred {name}({sig}).")
            else:
                out.append(f":- table {name}({sig}) = {{}}.")
            out += rules.get(n, [])
        out += self.extra
        channels, sends, counted = [], [], []
        for n in shown:
            cols, name = p.rel[n] or ["int"], self.names[n]
            vs = ", ".join(f"X{i}" for i in range(len(cols)))
            if kinds[n] == "output":
                row, ch = self.new_name(f"row_{name}"), self.new_name(f"out_{name}")
                channels.append(f":- data {row} = {row}({', '.join(cols)}).\n:- ext {ch} : ch(set({row})).")
                vs = ", ".join(f"X{len(sends)}_{i}" for i in range(len(cols)))
                sends.append(f"S{len(sends)} = @gpu all({row}({vs}) : {name}({vs})), {ch} ! S{len(sends)}")
                p.write = getattr(p, "write", []) + [(ch, n)]
            else:
                counted.append(f'rows_of(R, N) :- R = "{n}", N = count{{{vs} | {name}({vs})}}.')
        if counted:
            channels.append(":- data counted = counted(string, int).\n:- ext sizes : ch(counted).")
            out += [":- pred rows_of(-string, -int)."] + counted
            out.append(":- proc show_sizes(+list(counted)).\nshow_sizes([]).\nshow_sizes([X | L]) :- sizes ! X, show_sizes(L).")
            sends.append("L = @gpu all(counted(R, N) : rows_of(R, N)), once set::to_list(L, M), show_sizes(M)")
        head = [f"% From {source}, translated by from-souffle.py."] + [f"% {w}" for w in dict.fromkeys(p.warn)]
        return "\n".join(head + channels + out + ["main :- " + (",\n    ".join(sends) or "true") + "."]) + "\n"


def facts(p, source, target):
    """The fact files as tab-separated tables: Soufflé reads a cell as it stands, StreamLog's files know escapes."""
    for n, par in p.inputs.items():
        path = os.path.join(source, par.get("filename", n + ".facts"))
        data = open(path, encoding="utf-8").read()
        sep = par.get("delimiter", "\t")
        if "\\" in data:
            data = data.replace("\\", "\\\\")
        data = re.sub(r"^#", r"\\#", data, flags=re.M) if "#" in data else data
        if sep != "\t":
            data = data.replace("\t", "\\t").replace(sep, "\t")
        if not p.rel[n]:
            data = "0\n" if data.strip() else ""
        with open(os.path.join(target, n + ".tsv"), "w", encoding="utf-8", newline="\n") as f:
            f.write(data)


def main(argv):
    args, opts, sizes = [], {}, False
    it = iter(argv)
    for a in it:
        if a == "--sizes":
            sizes = True
        elif a in ("--facts", "--out"):
            opts[a] = next(it, None)
        elif a.startswith("-"):
            sys.exit(__doc__)
        else:
            args.append(a)
    if len(args) != 1 or None in opts.values():
        sys.exit(__doc__)
    path = args[0]
    name = os.path.splitext(os.path.basename(path))[0]
    out = opts.get("--out", ".")
    try:
        p = Parser(open(path, encoding="utf-8").read()).program()
        text = Writer(p, sizes).program(os.path.basename(path))
        os.makedirs(out, exist_ok=True)
        facts(p, opts.get("--facts", os.path.dirname(path) or "."), out)
    except Unsupported as e:
        sys.exit(f"{path}: not translated: {e}")
    except FileNotFoundError as e:
        sys.exit(f"{path}: no fact file {e.filename}")
    kl1 = os.path.join(out, name + ".kl1")
    with open(kl1, "w", encoding="utf-8") as f:
        f.write(text)
    writes = "".join(f" --write {ch}={os.path.join(out, n + '.csv')} --format {ch}=tsv" for ch, n in getattr(p, "write", []))
    print(f"streamlog run {kl1}{writes}")


if __name__ == "__main__":
    main(sys.argv[1:])
