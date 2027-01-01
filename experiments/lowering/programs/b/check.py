#!/usr/bin/env python3
"""Static acceptance of StreamLog programs, written from spec.md (v0.13.12) alone.

    python3 check.py FILE...

prints for each file   name <TAB> accept|reject <TAB> rule and reason (empty for accept).

The order of the work follows the specification:

  1. declarations   names (1.1), data types (1.2, 1.9), Ext and tables (1.6), signatures
  2. units          every clause and P0: typing with modes and capabilities (2.2 to 2.5),
                    then the instances of the unit are determined (2.7)
  3. the program    recursive groups (1.9), stratification (1.6), eligibility (3.6)

Types are found by unification.  Every use of a constructor, a set value, a literal and a call gets
fresh unknowns; the equations of the unit are solved; an integer literal that is left free is read
at int (2.7); any other unknown that is left is an open instance.
"""

import json
import os
import re
import sys
import threading


class Reject(Exception):
    def __init__(self, rule, reason):
        Exception.__init__(self, rule, reason)
        self.rule = rule
        self.reason = reason


# ------------------------------------------------------------------------------------------------
# Types.  A node may be forwarded to another one (union-find); an unknown has the kind '?', and
# an integer literal the kind '#', an unknown that can only be int or rat.

class T:
    __slots__ = ('k', 'name', 'nf', 'args', 'ref', 'what')

    def __init__(self, k, name=None, args=(), nf=False, what=None):
        self.k = k          # int rat string param data ch snd rcv fut set ? #
        self.name = name
        self.nf = nf        # of a parameter: name-free
        self.args = args    # of ch, snd, rcv: the payload, then the promise types
        self.ref = None
        self.what = what    # of an unknown: where it comes from


INT = T('int')
RAT = T('rat')
STRING = T('string')
CHANNELS = ('ch', 'snd', 'rcv')


def find(t):
    while t.ref is not None:
        if t.ref.ref is not None:
            t.ref = t.ref.ref
        t = t.ref
    return t


def show(t, depth=0):
    t = find(t)
    if depth > 4:
        return '…'
    if t.k in ('int', 'rat', 'string'):
        return t.k
    if t.k == '#':
        return 'int or rat'
    if t.k == '?':
        return '_'
    if t.k == 'param':
        return ('⋄' if t.nf else '') + t.name
    a = [show(x, depth + 1) for x in t.args]
    if t.k == 'data':
        return t.name + ('(' + ','.join(a) + ')' if a else '')
    if t.k in CHANNELS and len(a) > 1:
        return t.k + '(' + a[0] + ' ; ' + ','.join('prom(' + x + ')' for x in a[1:]) + ')'
    return t.k + '(' + ','.join(a) + ')'


def unify(a, b, rule, what):
    """a = b, or the rule `rule` does not apply."""
    todo = [(a, b)]
    while todo:
        x, y = todo.pop()
        x, y = find(x), find(y)
        if x is y:
            continue
        if x.k == '?':
            x.ref = y
            continue
        if y.k == '?':
            y.ref = x
            continue
        if x.k == '#' and y.k in ('#', 'int', 'rat'):
            x.ref = y
            continue
        if y.k == '#' and x.k in ('int', 'rat'):
            y.ref = x
            continue
        if (x.k != y.k or x.name != y.name or x.nf != y.nf or len(x.args) != len(y.args)):
            raise Reject(rule, '%s: %s is not %s' % (what, show(x), show(y)))
        if x.args:
            x.ref = y
            todo.extend(zip(x.args, y.args))


def subst(t, s):
    """t with the parameters replaced as s says (s: (name, nf) -> T)."""
    t = find(t)
    if t.k == 'param':
        return s.get((t.name, t.nf), t)
    if not t.args:
        return t
    args = tuple(subst(x, s) for x in t.args)
    if all(x is y for x, y in zip(args, t.args)):
        return t
    return T(t.k, t.name, args, t.nf)


def params_of(t, acc):
    """The type parameters that occur in t, added to the dict acc in their order."""
    todo = [t]
    while todo:
        x = find(todo.pop())
        if x.k == 'param':
            acc[(x.name, x.nf)] = x
        else:
            todo.extend(reversed(x.args))
    return acc


# ------------------------------------------------------------------------------------------------
# Names (1.1)

RESERVED_NS = {'int', 'rat', 'string', 'ord', 'set', 'list', 'option', 'pair', 'ch', 'fut',
               'prom', 'std'}
RESERVED_WORDS = {'member', 'tup', 'all', 'tabled', 'once', 'if', 'wait', 'spawn'}
RESERVED_TYPES = {'int', 'rat', 'string', 'set', 'ch', 'snd', 'rcv', 'fut', 'prom', 'list',
                  'option', 'pair'}
PRELUDE_SYMBOLS = {'nil', 'cons', 'none', 'some', 'pair'}


def text(x, what):
    if not isinstance(x, str) or x == '':
        raise Reject('§1', '%s has no name' % what)
    return x


def declared_name(name, what, is_type=False):
    """A name that a program declares: a data type, constructor, constant, predicate, table, proc."""
    text(name, what)
    parts = name.split('::')
    if len(parts) > 2 or '' in parts:
        raise Reject('§1.1', '%s %s: a qualified name has exactly two parts' % (what, name))
    if len(parts) == 2:
        if parts[0] in RESERVED_NS:
            raise Reject('§1.1', '%s %s: nothing can be declared in the reserved namespace %s'
                         % (what, name, parts[0]))
        return name
    if is_type:
        if name in RESERVED_TYPES:
            raise Reject('§1.1', '%s is the name of a built-in or prelude type' % name)
    else:
        if name in RESERVED_WORDS:
            raise Reject('§1.1', '%s is reserved and is not a %s' % (name, what))
        if name in PRELUDE_SYMBOLS:
            raise Reject('§1.1', '%s belongs to the prelude and is not declared again' % name)
    return name


def local_name(name, what):
    """Variables, type parameters, channels and futures are never qualified."""
    text(name, what)
    if '::' in name:
        raise Reject('§1.1', '%s %s: this kind of name is never qualified' % (what, name))
    return name


# ------------------------------------------------------------------------------------------------
# Literals (1.2)

INT_LITERAL = re.compile(r'-?(0|[1-9][0-9]*)\Z', re.ASCII)
RAT_LITERAL = re.compile(r'-?(0|[1-9][0-9]*)/[1-9][0-9]*\Z', re.ASCII)


def literal(t):
    """The kind of a literal, checked."""
    k, v = t['term'], t['value']
    if k == 'string':
        if not isinstance(v, str) or any(0xD800 <= ord(ch) <= 0xDFFF for ch in v):
            raise Reject('§1.2', 'a string is a sequence of Unicode scalar values')
        return
    if isinstance(v, int) and not isinstance(v, bool):
        v = str(v) if abs(v) < 10 ** 4000 else '1'
    if not isinstance(v, str):
        raise Reject('§1.2', 'a number without a numeral')
    if k == 'int' and not INT_LITERAL.match(v):
        raise Reject('§1.2', '%s is not an integer literal' % v[:40])
    if k == 'rat' and not RAT_LITERAL.match(v) and not INT_LITERAL.match(v):
        raise Reject('§1.2', '%s is not a rational literal' % v[:40])


# ------------------------------------------------------------------------------------------------
# Built-in predicates (1.8)

def _builtins():
    a = T('param', 'α', (), True)
    s = T('set', None, (a,))
    l = T('data', 'list', (a,))
    i, r, t = INT, RAT, STRING
    table = {
        'member': '-a +s',
        'int::add': '+i +i -i', 'int::sub': '+i +i -i', 'int::mul': '+i +i -i',
        'int::div': '+i +i -i', 'int::mod': '+i +i -i',
        'rat::add': '+r +r -r', 'rat::sub': '+r +r -r', 'rat::mul': '+r +r -r',
        'rat::div': '+r +r -r', 'rat::make': '+i +i -r', 'rat::num': '+r -i', 'rat::den': '+r -i',
        'rat::of_int': '+i -r', 'rat::floor': '+r -i',
        'ord::lt': '+a +a', 'ord::le': '+a +a', 'ord::eq': '+a +a', 'ord::ne': '+a +a',
        'string::length': '+t -i', 'string::concat': '+t +t -t', 'string::slice': '+t +i +i -t',
        'string::code': '+t +i -i', 'string::of_code': '+i -t', 'string::of_int': '+i -t',
        'string::to_int': '+t -i',
        'set::insert': '+a +s -s', 'set::union': '+s +s -s', 'set::inter': '+s +s -s',
        'set::diff': '+s +s -s', 'set::card': '+s -i', 'set::min': '+s -a', 'set::max': '+s -a',
        'set::to_list': '+s -l',
    }
    types = {'a': a, 's': s, 'l': l, 'i': i, 'r': r, 't': t}
    out = {}
    for name, sig in table.items():
        out[name] = Symbol(name, 'built-in', [(x[0], types[x[1]]) for x in sig.split()])
    return out


class Symbol:
    """A predicate, table, procedure or built-in with its signature: a list of (mode, type), the
    mode being '+', '-' or '!' (a promise parameter)."""

    def __init__(self, name, kind, sig):
        self.name = name
        self.kind = kind
        self.sig = sig
        self.params = {}
        for _, t in sig:
            params_of(t, self.params)
        self.clauses = []


BUILTINS = _builtins()
BASE = ('int', 'rat', 'string')
TESTS = {n for n, b in BUILTINS.items() if all(m == '+' for m, _ in b.sig)}
COMPUTING = {n for n, b in BUILTINS.items()
             if n != 'member' and any(m == '-' for m, _ in b.sig)
             and all(t.k in BASE for _, t in b.sig)}


class Data:
    def __init__(self, name, params):
        self.name = name
        self.params = params        # [(name, nf)]
        self.alts = []              # [(constructor, (T, …))]
        self.clean = True           # no ch, snd, rcv, fut in anything reachable


PRELUDE = [
    ('list', ['α'], [('nil', []), ('cons', ['α', ('list', 'α')])]),
    ('option', ['α'], [('none', []), ('some', ['α'])]),
    ('pair', ['α', 'β'], [('pair', ['α', 'β'])]),
    ('std::error', [], [('std::fail', []), ('std::poisoned', [('std::error',)]), ('std::closed', []),
                        ('std::dropped', []), ('std::aborted', [])]),
    ('std::outcome', [], [('std::done', []), ('std::failed', [('std::error',)])]),
]


def prelude_type(x):
    if isinstance(x, str):
        return T('param', x)
    return T('data', x[0], tuple(prelude_type(y) for y in x[1:]))


# ------------------------------------------------------------------------------------------------

def components(nodes, edges):
    """Strongly connected components: node -> number, and the size of each (Tarjan, iterative)."""
    index, low, comp, size = {}, {}, {}, []
    stack, on = [], set()
    for root in nodes:
        if root in index:
            continue
        index[root] = low[root] = len(index)
        stack.append(root)
        on.add(root)
        work = [(root, iter(edges.get(root, ())))]
        while work:
            v, it = work[-1]
            for w in it:
                if w not in index:
                    index[w] = low[w] = len(index)
                    stack.append(w)
                    on.add(w)
                    work.append((w, iter(edges.get(w, ()))))
                    break
                if w in on:
                    low[v] = min(low[v], index[w])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[v])
                if low[v] == index[v]:
                    n = 0
                    while True:
                        w = stack.pop()
                        on.discard(w)
                        comp[w] = len(size)
                        n += 1
                        if w == v:
                            break
                    size.append(n)
    return comp, size


class Var:
    """A variable of a unit; two binders of one spelling give two objects (2.1, alpha-renaming)."""
    __slots__ = ('name', 'type', 'promise')

    def __init__(self, name, type, promise=False):
        self.name = name
        self.type = type
        self.promise = promise


class Name:
    """A channel (type: its message type as a ch node) or a future (type: fut node)."""
    __slots__ = ('name', 'type', 'ext')

    def __init__(self, name, type, ext=False):
        self.name = name
        self.type = type
        self.ext = ext


def seq(x, what):
    if x is None:
        return []
    if not isinstance(x, list):
        raise Reject('§1', '%s is not a list' % what)
    return x


class Program:
    def __init__(self, doc):
        if not isinstance(doc, dict) or 'main' not in doc:
            raise Reject('§1.6', 'not a program: no initial process')
        self.doc = doc
        self.data = {}
        self.cons = {}          # constructor or constant -> (Data, arg types)
        self.preds = {}         # pred and table
        self.procs = {}
        self.ext = {}
        self.uses = []          # (kind, user, callee, type arguments, negative, where)
        self.gpu = []           # (form, predicate name)

    def check(self):
        self.declare_data()
        self.declare_symbols()
        self.check_ext()
        self.check_tables()
        for p in self.preds.values():
            if p.kind == 'pred':
                for n, c in enumerate(p.clauses):
                    Unit(self, 'clause %d of %s' % (n + 1, p.name), p).pure_clause(c)
        for q in self.procs.values():
            Unit(self, 'the clause of %s' % q.name, q).proc_clause(q.clauses[0])
        Unit(self, 'the initial process', None).initial(self.doc['main'])
        self.check_groups()
        self.check_eligible()

    # ---- types as written -------------------------------------------------------------------

    def type(self, j, scope, where, nf_due=None):
        """The type written as j.  scope: the parameters that may occur ({} = closed).
        The demands `this must be name-free` are checked here, or put into nf_due."""
        if not isinstance(j, dict) or not isinstance(j.get('type'), str):
            raise Reject('§1.2', '%s: not a type' % where)
        k = j['type']
        if k in BASE:
            return {'int': INT, 'rat': RAT, 'string': STRING}[k]
        if k == 'param':
            name, nf = local_name(j['name'], 'type parameter'), bool(j.get('name_free', False))
            if scope is not None and (name, nf) not in scope:
                raise Reject('§1.9', '%s: the type parameter %s%s %s' % (
                    where, '⋄' if nf else '', name,
                    'is not in scope' if scope else 'occurs where a closed type is required'))
            return T('param', name, (), nf)
        if k == 'data':
            name = j['name']
            d = self.data.get(name) if isinstance(name, str) else None
            if d is None:
                raise Reject('§1.2', '%s: %s is not a declared data type' % (where, name))
            args = tuple(self.type(x, scope, where, nf_due) for x in seq(j.get('args'), 'args'))
            if len(args) != len(d.params):
                raise Reject('§1.2', '%s: %s takes %d type arguments, not %d'
                             % (where, name, len(d.params), len(args)))
            for (pn, pnf), a in zip(d.params, args):
                if pnf:
                    self.demand(a, '§1.9', '%s: the parameter ⋄%s of %s' % (where, pn, name), nf_due)
            return T('data', name, args)
        if k in CHANNELS:
            args = [self.type(j['payload'], scope, where, nf_due)]
            args += [self.type(x, scope, where, nf_due) for x in seq(j.get('promises'), 'promises')]
            return T(k, None, tuple(args))
        if k == 'fut':
            return T('fut', None, (self.type(j['of'], scope, where, nf_due),))
        if k == 'set':
            e = self.type(j['of'], scope, where, nf_due)
            self.demand(e, '§1.2', '%s: the element type of a set' % where, nf_due)
            return T('set', None, (e,))
        raise Reject('§1.2', '%s: %s is not a value type' % (where, k))

    def demand(self, t, rule, what, nf_due=None):
        if nf_due is not None:
            nf_due.append((t, rule, what))
        elif not self.name_free(t):
            raise Reject(rule, '%s must be name-free, and %s is not' % (what, show(t)))

    def name_free(self, t, seen=None):
        """1.2; t is without unknowns."""
        seen = set() if seen is None else seen
        t = find(t)
        if t.k in BASE or t.k == '#':
            return True
        if t.k == 'param':
            return t.nf
        if t.k in CHANNELS or t.k == 'fut':
            return False
        if id(t) in seen:
            return True
        seen.add(id(t))
        if t.k == 'data' and not self.data[t.name].clean:
            return False
        return all(self.name_free(x, seen) for x in t.args)

    # ---- declarations -------------------------------------------------------------------------

    def declare_data(self):
        for name, params, alts in PRELUDE:
            d = self.data[name] = Data(name, [(p, False) for p in params])
            d.alts = [(g, tuple(prelude_type(x) for x in args)) for g, args in alts]
            for g, args in d.alts:
                self.cons[g] = (d, args)
        new = []
        for j in seq(self.doc.get('data'), 'data'):
            name = declared_name(j['name'], 'data type', True)
            if name in self.data:
                raise Reject('§1.1', 'the data type %s is declared twice' % name)
            params = []
            for p in seq(j.get('parameters'), 'parameters'):
                key = (local_name(p['name'], 'type parameter'), bool(p.get('name_free', False)))
                if key in params:
                    raise Reject('§1.9', 'the parameters of %s are not distinct' % name)
                params.append(key)
            self.data[name] = Data(name, params)
            new.append((self.data[name], j))
        due = []
        for d, j in new:
            for alt in seq(j.get('alternatives'), 'alternatives'):
                g = declared_name(alt['constructor'], 'constructor')
                if g in self.cons:
                    raise Reject('§1.2', 'the constructor %s is declared twice' % g)
                args = tuple(self.type(x, set(d.params), 'data %s' % d.name, due)
                             for x in seq(alt.get('args'), 'args'))
                d.alts.append((g, args))
                self.cons[g] = (d, args)
        # what each declaration uses, and whether names can be reached from it
        edges, dirty, occurrences = {}, set(), []
        for d in self.data.values():
            edges[d.name] = set()
            todo = [x for _, args in d.alts for x in args]
            while todo:
                t = find(todo.pop())
                if t.k in CHANNELS or t.k == 'fut':
                    dirty.add(d.name)
                if t.k == 'data':
                    edges[d.name].add(t.name)
                    occurrences.append((d.name, t))
                todo.extend(t.args)
        back = {}
        for a, bs in edges.items():
            for b in bs:
                back.setdefault(b, set()).add(a)
        todo = list(dirty)
        while todo:
            for a in back.get(todo.pop(), ()):
                if a not in dirty:
                    dirty.add(a)
                    todo.append(a)
        for name in dirty:
            self.data[name].clean = False
        # no polymorphic recursion
        comp, _ = components(list(self.data), edges)
        for user, t in occurrences:
            if comp[user] == comp[t.name]:
                for a in t.args:
                    if find(a).k != 'param':
                        raise Reject('§1.9', 'data %s uses %s, a member of its own group, at %s, '
                                     'which is not a parameter of %s' % (user, t.name, show(a), user))
        for t, rule, what in due:
            self.demand(t, rule, what)

    def signature(self, j, what, kind):
        sig = []
        for e in seq(j.get('signature'), 'signature'):
            if 'promise' in e:
                if kind != 'proc':
                    raise Reject('§1.3', '%s: only a procedure has promise parameters' % what)
                sig.append(('!', self.type(e['promise'], None, what)))
                continue
            mode = {'+': '+', '-': '-', '−': '-'}.get(e['mode'])
            if mode is None:
                raise Reject('§1.6', '%s: a mode is + or −' % what)
            if kind == 'table' and mode != '-':
                raise Reject('§1.6', '%s: the columns of a table have the mode −' % what)
            sig.append((mode, self.type(e['type'], {} if kind == 'table' else None, what)))
        return sig

    def declare_symbols(self):
        taken = {}

        def claim(name, what):
            declared_name(name, what)
            if name in self.cons:
                raise Reject('§1.1', '%s is a constructor and a %s' % (name, what))
            if name in taken:
                raise Reject('§1.1', '%s is declared twice, as %s and as %s'
                             % (name, taken[name], what))
            taken[name] = what

        for j in seq(self.doc.get('tables'), 'tables'):
            claim(j['name'], 'table')
            if seq(j.get('clauses'), 'clauses'):
                raise Reject('§1.6', 'the table %s heads a handwritten clause' % j['name'])
            s = Symbol(j['name'], 'table', self.signature(j, 'table ' + j['name'], 'table'))
            s.rows = seq(j.get('rows'), 'rows')
            self.preds[s.name] = s
        for j in seq(self.doc.get('predicates'), 'predicates'):
            claim(j['name'], 'predicate')
            s = Symbol(j['name'], 'pred', self.signature(j, 'pred ' + j['name'], 'pred'))
            s.clauses = seq(j.get('clauses'), 'clauses')
            self.preds[s.name] = s
        for j in seq(self.doc.get('procedures'), 'procedures'):
            claim(j['name'], 'procedure')
            s = Symbol(j['name'], 'proc', self.signature(j, 'proc ' + j['name'], 'proc'))
            s.clauses = seq(j.get('clauses'), 'clauses')
            if len(s.clauses) != 1:
                raise Reject('§1.6', 'the procedure %s has %d clauses and not exactly one'
                             % (s.name, len(s.clauses)))
            self.procs[s.name] = s
        for j in seq(self.doc.get('ext'), 'ext'):
            c = local_name(j['name'], 'channel')
            if c in self.ext:
                raise Reject('§1.1', 'the channel %s is declared twice in Ext' % c)
            if c in taken or c in self.cons:
                raise Reject('§1.1', '%s is a channel of Ext and another symbol' % c)
            self.ext[c] = j

    def check_ext(self):
        for c, j in self.ext.items():
            if seq(j.get('promises'), 'promises'):
                raise Reject('§1.2', 'the channel %s of Ext carries capabilities' % c)
            t = self.type(j['type'], {}, 'Ext %s' % c)
            if not self.name_free(t):
                raise Reject('§1.6', 'the payload type %s of %s in Ext is not external: not name-free'
                             % (show(t), c))
            if not self.inhabited(t):
                raise Reject('§1.6', 'the payload type %s of %s in Ext is not external: no value'
                             % (show(t), c))
            self.ext[c] = Name(c, T('ch', None, (t,)), True)

    def inhabited(self, t):
        """1.2, the least set; t is closed and name-free.  Whether an instance has a value depends
        only on which of its arguments have one, so the fixpoint runs over (type, those bits)."""
        value, grew = {}, [False]

        def look(t, env):
            t = find(t)
            if t.k == 'param':
                return env[(t.name, t.nf)]
            if t.k != 'data':
                return True
            key = (t.name, tuple(look(a, env) for a in t.args))
            if key not in value:
                value[key] = False
                grew[0] = True
            return value[key]

        while True:
            grew[0] = False
            result = look(t, {})
            for key in list(value):
                if not value[key]:
                    d = self.data[key[0]]
                    env = dict(zip(d.params, key[1]))
                    if any(all([look(a, env) for a in args]) for _, args in d.alts):
                        value[key] = True
                        grew[0] = True
            if not grew[0]:
                return result

    def check_tables(self):
        for s in self.preds.values():
            if s.kind != 'table':
                continue
            for row in s.rows:
                row = seq(row, 'a row')
                if len(row) != len(s.sig):
                    raise Reject('§1.6', 'a row of %s has %d entries for %d columns'
                                 % (s.name, len(row), len(s.sig)))
                u = Unit(self, 'a row of %s' % s.name, None)
                for a, (_, t) in zip(row, s.sig):
                    b = strip(a)
                    if not (b.get('term') in ('int', 'rat', 'string')
                            or b.get('term') == 'con' and not b.get('args')):
                        raise Reject('§1.6', 'a row of %s holds something that is not a constant'
                                     % s.name)
                    unify(u.term(a)[0], t, '§1.6', 'a row of %s' % s.name)
                u.solve()

    # ---- the whole program ----------------------------------------------------------------------

    def check_groups(self):
        edges = {}
        for kind, user, callee, _, _, _ in self.uses:
            edges.setdefault((kind, user), set()).add((kind, callee))
        nodes = [('pred', p.name) for p in self.preds.values() if p.kind == 'pred']
        nodes += [('proc', q) for q in self.procs]
        comp, size = components(nodes, edges)
        for kind, user, callee, args, _, where in self.uses:
            if comp[(kind, user)] == comp[(kind, callee)]:
                for a in args:
                    if find(a).k != 'param':
                        raise Reject('§1.9', '%s uses %s, a member of its own group, at %s, which is '
                                     'not a parameter of %s' % (where, callee, show(a), user))
        for kind, user, callee, _, negative, where in self.uses:
            if negative and comp[(kind, user)] == comp[(kind, callee)]:
                raise Reject('§1.6', 'not stratified: %s uses %s, a member of its own group, '
                             'negatively' % (where, callee))
        self.recursive = {p for _, p in nodes
                          if size[comp.get(('pred', p), 0)] > 1
                          or ('pred', p) in edges.get(('pred', p), ())}
        self.pred_edges = {u: {c for _, c in cs} for (k, u), cs in edges.items() if k == 'pred'}

    def check_eligible(self):
        flat = {}
        for form, name in self.gpu:
            p = self.preds.get(name)
            if p is None:
                raise Reject('§3.6', '%s: %s is a built-in and not GPU-eligible' % (form, name))
            if p.kind == 'table':
                continue
            todo, seen = [name], {name}
            while todo:
                q = todo.pop()
                if q not in flat:
                    flat[q] = self.not_flat(self.preds[q])
                if flat[q]:
                    raise Reject('§3.6', '%s: %s is not GPU-eligible: %s' % (form, name, flat[q]))
                for r in self.pred_edges.get(q, ()):
                    if r not in seen:
                        seen.add(r)
                        todo.append(r)

    def scalar(self, t):
        """A base type or an enumeration."""
        t = find(t)
        return t.k in BASE or t.k == 'data' and not any(args for _, args in self.data[t.name].alts)

    def row_type(self, t):
        """'simple' for a base type or an enumeration, 'record' for a record type, or None."""
        t = find(t)
        if self.scalar(t):
            return 'simple'
        if t.k != 'data':
            return None
        d = self.data[t.name]
        s = dict(zip(d.params, t.args))
        if all(self.scalar(subst(a, s)) for _, args in d.alts for a in args):
            return 'record'
        return None

    def not_flat(self, p):
        """None, or why the pred p is not flat (3.6)."""
        if p.params:
            return 'the signature of %s is not closed' % p.name
        element = {}
        for i, (m, t) in enumerate(p.sig):
            if m == '+':
                t = find(t)
                kind = self.row_type(t.args[0]) if t.k == 'set' else None
                if kind is None:
                    return 'the input %d of %s is not a relation position' % (i + 1, p.name)
                element[i] = kind
        for n, c in enumerate(p.clauses):
            rel = {c['parameters'][i]: kind for i, kind in element.items()}
            why = self.clause_not_flat(p, c['body'], rel)
            if why:
                return 'clause %d of %s: %s' % (n + 1, p.name, why)
        return None

    def clause_not_flat(self, p, body, rel):

        def simple(t, rel):
            t = strip(t)
            if t['term'] == 'var':
                return t['name'] not in rel
            return t['term'] in ('int', 'rat', 'string') or t['term'] == 'con' and not t.get('args')

        def atom(q, rel):
            """(form of 2 to 5, or None; why not)"""
            name, args = q['predicate'], q['args']
            if name == 'member':
                s = strip(args[1])
                if s['term'] != 'var' or s['name'] not in rel:
                    return None, 'member of something that is not a relation parameter'
                t = strip(args[0])
                if rel[s['name']] == 'simple':
                    return (4, None) if simple(t, rel) else (None, 'member with a term that is not simple')
                if t['term'] == 'con' and all(simple(x, rel) for x in t.get('args') or ()):
                    return 4, None
                return None, 'member at a record type without a constructor pattern'
            if name in BUILTINS:
                form = 3 if name in TESTS else 5 if name in COMPUTING else None
                if form is None:
                    return None, '%s is neither a test nor a computing built-in' % name
                if not all(simple(x, rel) for x in args):
                    return None, 'an argument of %s is not a simple term' % name
                return form, None
            for x, (m, _) in zip(args, self.preds[name].sig):
                if m == '+':
                    x = strip(x)
                    if x['term'] != 'var' or x['name'] not in rel:
                        return None, 'a relation position of %s holds something else than a relation ' \
                                     'parameter' % name
                elif not simple(x, rel):
                    return None, 'an argument of %s is not a simple term' % name
            return 2, None

        rel = dict(rel)
        for g in body:
            k = g['goal']
            creates = False
            if k == 'exists':
                rel.pop(g['variable'], None)
            elif k == 'unify':
                if not (simple(g['left'], rel) and simple(g['right'], rel)):
                    return 'an equation between terms that are not simple'
            elif k in ('call', 'not'):
                form, why = atom(g['query'], rel)
                if form is None:
                    return why
                creates = k == 'call' and form == 5
            else:
                inner = dict(rel)
                for z in g['tuple']:
                    inner.pop(z['variable'], None)
                form, why = atom(g['query'], inner)
                if form is None:
                    return why
                if form not in (2, 4):
                    return 'an aggregate over %s' % g['query']['predicate']
                if not simple(g['destination'], rel):
                    return 'the destination of an aggregate is not a simple term'
                creates = True
            if creates and p.name in self.recursive:
                return 'it creates values (%s), and the group of %s is recursive' % (
                    'an aggregate' if k == 'aggregate' else g['query']['predicate'], p.name)
        return None


def strip(t):
    """A term without its ascriptions (1.3: the term (t : τ) is the term t)."""
    while t.get('term') == 'ascription':
        t = t['of']
    return t


# ------------------------------------------------------------------------------------------------

class Unit:
    """A clause, or the initial process: contexts, equations between types, and §2.7."""

    def __init__(self, program, where, symbol):
        self.program = program
        self.where = where
        self.symbol = symbol
        self.scope = symbol.params if symbol else {}
        self.unknowns = []
        self.due = []           # (type, rule, what): must be name-free when solved
        self.vars = {}          # spelling -> Var
        self.names = {}         # spelling -> Name

    def fail(self, rule, reason):
        raise Reject(rule, '%s: %s' % (self.where, reason))

    def written(self, j):
        return self.program.type(j, self.scope, self.where)

    def same(self, a, b, rule, what):
        unify(a, b, rule, '%s: %s' % (self.where, what))

    def unknown(self, k, what):
        t = T(k, what=what)
        self.unknowns.append(t)
        return t

    def instance(self, params, what):
        s = {}
        for key in params:
            s[key] = self.unknown('?', what)
            if key[1]:
                self.due.append((s[key], '§1.9', 'the parameter ⋄%s of %s' % (key[0], what)))
        return s

    def solve(self):
        """2.7: read the literals, refuse open instances, then check the marks."""
        opened = None
        for t in self.unknowns:
            r = find(t)
            if r.k == '#':
                r.ref = INT
            elif r.k == '?' and opened is None:
                opened = t
        # an unknown inside its own solution has no (finite) type
        state = {}
        for t in self.unknowns:
            work = [(find(t), False)]
            while work:
                x, done = work.pop()
                if done:
                    state[id(x)] = 2
                elif state.get(id(x)) == 1:
                    self.fail('§2.2', 'a term would have a type that contains itself')
                elif id(x) not in state and x.args:
                    state[id(x)] = 1
                    work.append((x, True))
                    for a in x.args:
                        a = find(a)
                        if state.get(id(a)) == 1:
                            self.fail('§2.2', 'a term would have a type that contains itself')
                        work.append((a, False))
        if opened is not None:
            self.fail('§2.7', 'open instance: the type of %s is not determined' % opened.what)
        seen = set()
        for t, rule, what in self.due:
            if not self.program.name_free(t, seen):
                self.fail(rule, '%s must be name-free, and %s is not' % (what, show(t)))

    # ---- terms (2.2) ----------------------------------------------------------------------------

    def term(self, t, pure=False):
        """(type, the set of the variables of t)"""
        vs = set()
        return self._term(t, vs, pure), vs

    def _term(self, t, vs, pure):
        if not isinstance(t, dict) or 'term' not in t:
            self.fail('§1.3', 'a write capability, or something else, where a term is expected')
        k = t['term']
        if k == 'var':
            v = self.vars.get(t['name'])
            if v is None:
                self.fail('§2.2 (var)', 'the variable %s is not in scope' % t['name'])
            if v.promise:
                self.fail('§2.1', 'the promise variable %s stands where a term is expected' % v.name)
            vs.add(v)
            return v.type
        if k == 'int':
            literal(t)
            return self.unknown('#', 'a literal')
        if k == 'rat':
            literal(t)
            return RAT
        if k == 'string':
            literal(t)
            return STRING
        if k == 'con':
            c = self.program.cons.get(t['name'])
            if c is None:
                self.fail('§2.2 (con)', '%s is not a declared constructor or constant' % t['name'])
            d, types = c
            args = seq(t.get('args'), 'args')
            if len(args) != len(types):
                self.fail('§2.2 (con)', '%s takes %d arguments, not %d'
                          % (t['name'], len(types), len(args)))
            s = self.instance(d.params, t['name'])
            for a, ty in zip(args, types):
                self.same(self._term(a, vs, pure), subst(ty, s), '§2.2 (con)',
                          'an argument of %s' % t['name'])
            return T('data', d.name, tuple(s[p] for p in d.params))
        if k == 'set':
            inner = set()
            e = self.unknown('?', 'the elements of a set value')
            for x in seq(t['elements'], 'elements'):
                self.same(self._term(x, inner, pure), e, '§2.2 (set)', 'the elements of a set value')
            if inner:
                self.fail('§1.3', 'a set with a variable in it is not a term')
            self.due.append((e, '§2.2 (set)', 'the element type of a set value'))
            return T('set', None, (e,))
        if k == 'ascription':
            ty = self.written(t['as'])
            self.same(self._term(t['of'], vs, pure), ty, '§2.2 (asc)', 'an ascription')
            return ty
        if k in ('name', 'end'):
            if pure:
                self.fail('§1.4', 'the name %s in a pure goal' % t['name'])
            n = self.names.get(t['name'])
            if n is None:
                self.fail('§2.2 (chan)', 'the name %s is not in scope' % t['name'])
            if k == 'name':
                return n.type
            if n.type.k != 'ch':
                self.fail('§1.3', '%s is a future and has no ends' % n.name)
            if n.ext:
                self.fail('§1.3', 'the channel %s of Ext has no ends' % n.name)
            pole = {'send': 'snd', 'receive': 'rcv'}.get(t['pole'])
            if pole is None:
                self.fail('§1.3', 'an end is the send end or the receive end')
            return T(pole, None, n.type.args)
        self.fail('§1.3', '%s is not a form of term' % k)

    # ---- queries (2.3) --------------------------------------------------------------------------

    def query(self, q, ground, pure, negative=False, used=True):
        """Checks p(ū); gives (variables of the outputs, all variables, the Symbol)."""
        name, args = q['predicate'], seq(q['args'], 'args')
        p = self.program.preds.get(name) or BUILTINS.get(name)
        if p is None:
            self.fail('§2.3', '%s is not a predicate' % name)
        if len(args) != len(p.sig):
            self.fail('§2.3', '%s takes %d arguments, not %d' % (name, len(p.sig), len(args)))
        s = self.instance(p.params, name)
        outs, every = set(), set()
        for i, (a, (m, ty)) in enumerate(zip(args, p.sig)):
            t, vs = self.term(a, pure)
            self.same(t, subst(ty, s), '§2.3 (query)', 'argument %d of %s' % (i + 1, name))
            every |= vs
            if m == '-':
                outs |= vs
            else:
                for v in vs:
                    if v not in ground:
                        self.fail('§2.3 (query)', '%s is not ground at the input %d of %s'
                                  % (v.name, i + 1, name))
        if self.symbol is not None and self.symbol.kind == 'pred' and p.kind == 'pred':
            self.program.uses.append(('pred', self.symbol.name, name,
                                      [s[k] for k in p.params], negative, self.where))
        return outs, every, p

    # ---- pure clauses (2.4) -----------------------------------------------------------------------

    def head(self, clause):
        names = seq(clause['parameters'], 'parameters')
        sig = self.symbol.sig
        if len(names) != len(sig):
            self.fail('§1.6', 'the head has %d parameters for %d positions' % (len(names), len(sig)))
        for n in names:
            local_name(n, 'variable')
        if len(set(names)) != len(names):
            self.fail('§1.6', 'the head is not linear')
        made = []
        for n, (m, t) in zip(names, sig):
            v = self.vars[n] = Var(n, t, m == '!')
            made.append((m, v))
        return made

    def pure_clause(self, clause):
        made = self.head(clause)
        ground = {v for m, v in made if m == '+'}
        owed = [v for m, v in made if m == '-']
        for g in seq(clause['body'], 'body'):
            k = g.get('goal')
            if k == 'unify':
                t1, v1 = self.term(g['left'], True)
                t2, v2 = self.term(g['right'], True)
                self.same(t1, t2, '§2.4 (p-unify)', 'an equation')
                if v1 <= ground or v2 <= ground:
                    ground |= v1 | v2
            elif k == 'call':
                ground |= self.query(g['query'], ground, True)[0]
            elif k == 'exists':
                v = Var(local_name(g['variable'], 'variable'), self.written(g['type']))
                self.vars[v.name] = v
                ground.discard(v)
                owed.append(v)
            elif k == 'not':
                _, every, p = self.query(g['query'], ground, True, True)
                for v in every:
                    if v not in ground:
                        self.fail('§2.4 (p-not)', '%s is not ground at the negated call of %s'
                                  % (v.name, p.name))
            elif k == 'aggregate':
                self.aggregate(g, ground)
            else:
                self.fail('§1.4', '%s is not a pure goal' % k)
        for v in owed:
            if v not in ground:
                self.fail('§2.4 (p-end)', '%s is not ground at the end' % v.name)
        self.solve()

    def aggregate(self, g, ground):
        agg = g['aggregate']
        if agg not in ('count', 'sum', 'min', 'max'):
            self.fail('§1.4', '%s is not an aggregate' % agg)
        outside = self.vars
        self.vars = dict(outside)
        zs = []
        for z in seq(g['tuple'], 'tuple'):
            v = Var(local_name(z['variable'], 'variable'), self.written(z['type']))
            if any(v.name == w.name for w in zs):
                self.fail('§1.4', 'the tuple of an aggregate binds %s twice' % v.name)
            zs.append(v)
            self.vars[v.name] = v
        outs, every, p = self.query(g['query'], ground, True, True)
        self.vars = outside
        for v in zs:
            if v not in every:
                self.fail('§1.4', 'the tuple variable %s does not occur in the atom of the aggregate'
                          % v.name)
            if v not in outs:
                self.fail('§2.4 (p-agg)', 'the atom does not ground the tuple variable %s' % v.name)
        for v in every:
            if v not in ground and v not in zs:
                self.fail('§2.4 (p-agg)', '%s is in the group of the aggregate and not ground' % v.name)
        if agg == 'count':
            result = INT
        else:
            if not zs:
                self.fail('§1.4', '%s without an aggregated variable' % agg)
            result = find(zs[0].type)
            if agg == 'sum' and result.k not in ('int', 'rat'):
                self.fail('§2.4 (p-agg)', 'sum at the type %s' % show(result))
            if agg != 'sum' and not self.program.name_free(result):
                self.fail('§2.4 (p-agg)', '%s at the type %s, which is not name-free'
                          % (agg, show(result)))
        t, vs = self.term(g['destination'], True)
        self.same(t, result, '§2.4 (p-agg)', 'the destination of %s' % agg)
        ground |= vs

    # ---- processes (2.5) ----------------------------------------------------------------------------

    def proc_clause(self, clause):
        self.names = dict(self.program.ext)
        made = self.head(clause)
        ground = {v for m, v in made if m == '+'}
        self.owed = [v for m, v in made if m == '-']
        spent = self.process(clause['body'], ground)
        for m, v in made:
            if m == '!' and v not in spent:
                self.fail('§2.5 (end)', 'the promise %s is not used' % v.name)
        self.solve()

    def initial(self, p):
        self.names = dict(self.program.ext)
        self.owed = []
        self.process(p, set())
        self.solve()

    def process(self, p, ground):
        """Types p and gives the set of the capabilities that p uses up.  As nothing can be dropped
        or copied, this set is determined by p, and the linear context must be equal to it; every
        binder checks that its own capability is in the set.  The call owns self.vars, self.names and
        ground and may change them; the branches get copies."""
        spent = set()           # used in front of the place reached
        binders = []            # capabilities bound in front of the place reached
        while True:
            k = p.get('process') if isinstance(p, dict) else None
            if k == '0':
                for v in self.owed:
                    if v not in ground:
                        self.fail('§2.5 (end)', 'the output %s is not ground at 0' % v.name)
                rest = set()
                break
            if k == 'act':
                self.action(p['act'], ground, spent, binders)
                p = p['then']
                continue
            if k == 'exists':
                v = Var(local_name(p['variable'], 'variable'), self.written(p['type']))
                self.vars[v.name] = v
                p = p['in']
                continue
            if k == 'new channel':
                kappa = p['capacity']
                if isinstance(kappa, str) and re.match(r'[1-9][0-9]*\Z', kappa, re.ASCII):
                    kappa = 1
                if isinstance(kappa, bool) or not isinstance(kappa, int) or kappa < 1:
                    self.fail('§1.1', 'the capacity of a channel is a positive integer')
                args = [self.written(p['payload'])]
                args += [self.written(x) for x in seq(p.get('promises'), 'promises')]
                n = Name(local_name(p['name'], 'channel'), T('ch', None, tuple(args)))
                self.names[n.name] = n
                p = p['in']
                continue
            if k == 'new future':
                n = Name(local_name(p['name'], 'future'), T('fut', None, (self.written(p['type']),)))
                self.names[n.name] = n
                binders.append(n)
                p = p['in']
                continue
            if k == 'if':
                outs, _, _ = self.query(p['query'], ground, False)
                a = self.branch(p['then'], ground | outs)
                b = self.branch(p['else'], set(ground))
                rest = self.agree(a, b, '§2.5 (if)')
                break
            if k == 'on':
                x, ys = self.receive(p, ground)
                a = self.branch(p['then'], ground | {x}, [x] + ys)
                for y in ys:
                    if y not in a:
                        self.fail('§2.5 (end)', 'the received promise %s is not used' % y.name)
                    a.discard(y)
                b = self.branch(p['else'], set(ground))
                rest = self.agree(a, b, '§2.5 (on)')
                break
            if k == 'par':
                if self.symbol is not None:
                    self.fail('§1.6', 'the body of a procedure contains |')
                a = self.branch(p['left'], set(ground))
                b = self.branch(p['right'], set(ground))
                for w in a:
                    if w in b:
                        self.fail('§2.5 (par)', 'both components use the capability of %s' % w.name)
                rest = a | b
                break
            self.fail('§1.5', '%s is not a form of process' % k)
        for w in rest:
            if w in spent:
                self.fail('§2.5 (bind)', 'the capability of %s is used again after it was bound or '
                          'moved' % w.name)
        rest |= spent
        for n in binders:
            if n not in rest:
                self.fail('§2.5 (end)', 'the promise of %s is not used' % n.name)
            rest.discard(n)
        return rest

    def branch(self, p, ground, bind=()):
        vars, names = self.vars, self.names
        self.vars, self.names = dict(vars), dict(names)
        for v in bind:
            self.vars[v.name] = v
        spent = self.process(p, ground)
        self.vars, self.names = vars, names
        return spent

    def agree(self, a, b, rule):
        for w in a ^ b:
            self.fail(rule, 'only one branch uses the capability of %s' % w.name)
        return a

    def position(self, t, ground, rule):
        """A channel or future position k: a name, an end or a variable (1.5); its type."""
        if not isinstance(t, dict) or t.get('term') not in ('var', 'name', 'end'):
            self.fail('§1.5', 'a channel or future position holds something else than a name or '
                      'a variable')
        ty, vs = self.term(t)
        for v in vs:
            if v not in ground:
                self.fail(rule, 'the channel or future %s is not ground' % v.name)
        return find(ty)

    def receive(self, r, ground):
        """What k(x ; ȳ) and on k(x ; ȳ) share: the new variables."""
        ty = self.position(r['channel'], ground, '§2.5 (recv)')
        if ty.k not in ('ch', 'rcv'):
            self.fail('§2.5 (recv)', 'a receive on something of the type %s' % show(ty))
        names = [r['variable']] + seq(r.get('promises'), 'promises')
        for n in names:
            local_name(n, 'variable')
        if len(set(names)) != len(names):
            self.fail('§2.1', 'the binders of a receive are not distinct')
        if len(names) != len(ty.args):
            self.fail('§2.5 (recv)', 'a receive of %d capabilities on a channel that carries %d'
                      % (len(names) - 1, len(ty.args) - 1))
        made = [Var(n, t, i > 0) for i, (n, t) in enumerate(zip(names, ty.args))]
        return made[0], made[1:]

    def capability(self, w, ty, spent, rule):
        """A write capability w of the type prom(ty), taken out of the linear context."""
        if not isinstance(w, dict) or 'capability' not in w:
            self.fail('§1.3', 'a term where a write capability is expected')
        k, n = w['capability'], w['name']
        if k == 'future':
            o = self.names.get(n)
            if o is None or o.type.k != 'fut':
                self.fail(rule, '%s! is not the capability of a future in scope' % n)
            own = o.type.args[0]
        elif k == 'variable':
            o = self.vars.get(n)
            if o is None or not o.promise:
                self.fail(rule, '%s is not a promise variable in scope' % n)
            own = o.type
        else:
            self.fail('§1.3', '%s is not a form of write capability' % k)
        if o in spent:
            self.fail(rule, 'the capability of %s is used twice' % n)
        self.same(own, ty, rule, 'the capability of %s' % n)
        spent.add(o)

    def action(self, a, ground, spent, binders):
        k = a['action']
        if k == 'send':
            ty = self.position(a['channel'], ground, '§2.5 (send)')
            if ty.k not in ('ch', 'snd'):
                self.fail('§2.5 (send)', 'a send on something of the type %s' % show(ty))
            t, vs = self.term(a['value'])
            self.same(t, ty.args[0], '§2.5 (send)', 'the value of a send')
            self.need(vs, ground, '§2.5 (send)', 'in the value of a send')
            ws = seq(a.get('capabilities'), 'capabilities')
            if len(ws) != len(ty.args) - 1:
                self.fail('§2.5 (send)', 'a send of %d capabilities on a channel that carries %d'
                          % (len(ws), len(ty.args) - 1))
            for w, s in zip(ws, ty.args[1:]):
                self.capability(w, s, spent, '§2.5 (send)')
        elif k == 'receive':
            x, ys = self.receive(a, ground)
            self.vars[x.name] = x
            ground.add(x)
            for y in ys:
                self.vars[y.name] = y
                binders.append(y)
        elif k == 'unify':
            t1, v1 = self.term(a['left'])
            t2, v2 = self.term(a['right'])
            self.same(t1, t2, '§2.5 (unify)', 'an equation')
            if v1 <= ground or v2 <= ground:
                ground |= v1 | v2
        elif k == 'resolve':
            t, vs = self.term(a['value'])
            self.need(vs, ground, '§2.5 (bind)', 'in the value of a promise')
            self.capability(a['promise'], t, spent, '§2.5 (bind)')
        elif k == 'wait':
            ty = self.position(a['future'], ground, '§2.5 (wait)')
            if ty.k != 'fut':
                self.fail('§2.5 (wait)', 'a wait on something of the type %s' % show(ty))
            x = Var(local_name(a['variable'], 'variable'), ty.args[0])
            self.vars[x.name] = x
            ground.add(x)
        elif k in ('call', 'spawn', 'group'):
            self.call(a, k, ground, spent)
        elif k == 'once':
            ground |= self.query(a['query'], ground, False)[0]
        elif k == 'all':
            form = a['form']
            if form not in ('all', 'tabled all', '@gpu all'):
                self.fail('§1.5', '%s is not a form of query' % form)
            rule = '§2.5 (all)' if form == 'all' else '§2.5 (gpu)'
            outs, _, p = self.query(a['query'], ground, False)
            t, vs = self.term(a['template'])
            self.need(vs, ground | outs, rule, 'in the template')
            d, ds = self.term(a['destination'])
            self.same(d, T('set', None, (t,)), rule, 'the destination of %s' % form)
            self.due.append((t, rule, 'the type of the template'))
            ground |= ds
            if form != 'all':
                self.program.gpu.append((form, p.name))
        else:
            self.fail('§1.5', '%s is not a form of action' % k)

    def need(self, vs, ground, rule, what):
        for v in vs:
            if v not in ground:
                self.fail(rule, '%s is not ground %s' % (v.name, what))

    def call(self, a, k, ground, spent):
        name, args = a['procedure'], seq(a['args'], 'args')
        rule = '§2.5 (%s)' % {'call': 'proc', 'spawn': 'spawn', 'group': 'group'}[k]
        q = self.program.procs.get(name)
        if q is None:
            self.fail(rule, '%s is not a procedure' % name)
        if len(args) != len(q.sig):
            self.fail(rule, '%s takes %d arguments, not %d' % (name, len(q.sig), len(args)))
        if k != 'call' and any(m == '-' for m, _ in q.sig):
            self.fail(rule, '%s has an output and cannot run in another task' % name)
        if k == 'group':
            self.capability(a['outcome'], T('data', 'std::outcome'), spent, rule)
        s = self.instance(q.params, name)
        outs = set()
        for i, (e, (m, ty)) in enumerate(zip(args, q.sig)):
            ty = subst(ty, s)
            if m == '!':
                self.capability(e, ty, spent, rule)
                continue
            t, vs = self.term(e)
            self.same(t, ty, rule, 'argument %d of %s' % (i + 1, name))
            if m == '+':
                self.need(vs, ground, rule, 'at the input %d of %s' % (i + 1, name))
            else:
                outs |= vs
        ground |= outs
        if self.symbol is not None:
            self.program.uses.append(('proc', self.symbol.name, name, [s[x] for x in q.params], False,
                                      self.where))


# ------------------------------------------------------------------------------------------------

def verdict(path):
    """('accept', '') or ('reject', reason)"""
    try:
        with open(path, 'rb') as f:
            doc = json.loads(f.read().decode('utf-8-sig'))
        Program(doc).check()
        return 'accept', ''
    except Reject as r:
        return 'reject', '%s: %s' % (r.rule, r.reason)
    except (OSError, ValueError) as e:
        return 'reject', '§1: not a program: %s' % e
    except RecursionError:
        return 'reject', '§1: not a program: nested too deeply to be read'
    except Exception as e:
        # a part is missing or is not what FORMAT.md says: this is no abstract syntax of §1
        return 'reject', '§1: not a program: malformed (%s: %s)' % (type(e).__name__, e)


def main(paths):
    for path in paths:
        name = os.path.splitext(os.path.basename(path))[0]
        v, why = verdict(path)
        line = '%s\t%s\t%s\n' % (name, v, re.sub(r'\s+', ' ', why)[:300])
        sys.stdout.buffer.write(line.encode('utf-8', 'backslashreplace'))
        sys.stdout.buffer.flush()


if __name__ == '__main__':
    sys.setrecursionlimit(1000000)
    threading.stack_size(512 * 1024 * 1024)
    thread = threading.Thread(target=main, args=(sys.argv[1:],))
    thread.start()
    thread.join()
