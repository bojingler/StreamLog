#!/usr/bin/env python3
"""Accept or reject StreamLog programs given in the neutral form of FORMAT.md.

The rules are those of spec.md (v0.13.12), Sections 1, 2 and 3.6; the paragraph
or rule name that a program breaks is printed with each rejection.

Order of the checks:
  1. data declarations (1.1, 1.2, 1.9)          class Decls
  2. Ext, pred, table, proc signatures (1.6)    class Decls
  3. dependency graph, stratification (1.6)     class Decls
  4. each clause and the initial process:       class Unit
     scope, modes, types, capabilities, then instances (2.1 to 2.5, 2.7)
  5. GPU-eligibility, where a query needs it (3.6)   class Flat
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


# ---------------------------------------------------------------- types (1.2)
#
# Types are interned: equal types without unknowns are one object. An unknown
# (kind 'var') stands for a type argument that the program does not write.

class T(object):
    __slots__ = ('kind', 'name', 'args', 'open', 'ref', 'lit', 'where')

    def __init__(self, kind, name, args, is_open):
        self.kind = kind
        self.name = name
        self.args = args
        self.open = is_open      # contains an unknown
        self.ref = None          # unknowns: what it was found to be
        self.lit = False         # unknowns: the type of an integer literal
        self.where = None        # unknowns: what it belongs to


_interned = {}


def mk(kind, name=None, args=()):
    key = (kind, name, args)     # T hashes by identity
    t = _interned.get(key)
    if t is None:
        t = T(kind, name, args, any(a.open for a in args))
        _interned[key] = t
    return t


INT, RAT, STRING = mk('int'), mk('rat'), mk('string')
BASE = (INT, RAT, STRING)
CHANNELS = ('ch', 'snd', 'rcv')


def param(name, name_free):
    return mk('param', (name, bool(name_free)))


def find(t):
    while t.kind == 'var' and t.ref is not None:
        t = t.ref
    return t


def zonk(t, memo=None):
    """The type with everything put in that is known about its unknowns."""
    t = find(t)
    if not t.open or t.kind == 'var':
        return t
    if memo is None:
        memo = {}
    r = memo.get(t)
    if r is None:
        r = mk(t.kind, t.name, tuple(zonk(a, memo) for a in t.args))
        memo[t] = r
    return r


def subst(t, sigma, memo=None):
    if t.kind == 'param':
        return sigma.get(t, t)
    if not t.args or not sigma:
        return t
    if memo is None:
        memo = {}
    r = memo.get(t)
    if r is None:
        r = mk(t.kind, t.name, tuple(subst(a, sigma, memo) for a in t.args))
        memo[t] = r
    return r


def params_of(t, out=None, seen=None):
    """The type parameters in t, in the order of their first occurrence."""
    if out is None:
        out, seen = [], set()
    if t in seen:
        return out
    seen.add(t)
    if t.kind == 'param':
        out.append(t)
    for a in t.args:
        params_of(a, out, seen)
    return out


def show(t, depth=0):
    t = find(t)
    if depth > 6:
        return '…'
    if t.kind == 'var':
        return 'int or rat' if t.lit else '?'
    if t.kind == 'param':
        return ('⋄' if t.name[1] else '') + t.name[0]
    if t.kind in CHANNELS:
        s = show(t.args[0], depth + 1)
        if len(t.args) > 1:
            s += ' ; ' + ', '.join('prom(%s)' % show(a, depth + 1) for a in t.args[1:])
        return '%s(%s)' % (t.kind, s)
    name = t.name if t.kind == 'data' else t.kind
    if not t.args:
        return name
    return '%s(%s)' % (name, ', '.join(show(a, depth + 1) for a in t.args))


# ------------------------------------------------------ built-ins (1.8), names

BUILTIN_TABLE = '''
member -a +s(a)
int::add +i +i -i
int::sub +i +i -i
int::mul +i +i -i
int::div +i +i -i
int::mod +i +i -i
rat::add +q +q -q
rat::sub +q +q -q
rat::mul +q +q -q
rat::div +q +q -q
rat::make +i +i -q
rat::num +q -i
rat::den +q -i
rat::of_int +i -q
rat::floor +q -i
ord::lt +a +a
ord::le +a +a
ord::eq +a +a
ord::ne +a +a
string::length +t -i
string::concat +t +t -t
string::slice +t +i +i -t
string::code +t +i -i
string::of_code +i -t
string::of_int +i -t
string::to_int +t -i
set::insert +a +s(a) -s(a)
set::union +s(a) +s(a) -s(a)
set::inter +s(a) +s(a) -s(a)
set::diff +s(a) +s(a) -s(a)
set::card +s(a) -i
set::min +s(a) -a
set::max +s(a) -a
set::to_list +s(a) -l(a)
'''


def _builtins():
    a = param('α', True)
    types = {'a': a, 'i': INT, 'q': RAT, 't': STRING, 's(a)': mk('set', None, (a,)),
             'l(a)': mk('data', 'list', (a,))}
    table = {}
    for line in BUILTIN_TABLE.split('\n'):
        words = line.split()
        if words:
            table[words[0]] = [(w[0], types[w[1:]]) for w in words[1:]]
    return table


BUILTINS = _builtins()
RESERVED_NAMESPACES = frozenset(('int', 'rat', 'string', 'ord', 'set', 'list', 'option',
                                 'pair', 'ch', 'fut', 'prom', 'std'))
RESERVED_WORDS = frozenset(('member', 'tup', 'all', 'tabled', 'once', 'if', 'wait', 'spawn'))
RESERVED_TYPES = frozenset(('int', 'rat', 'string', 'set', 'ch', 'snd', 'rcv', 'fut', 'prom',
                            'list', 'option', 'pair'))
PRELUDE_SYMBOLS = frozenset(('nil', 'cons', 'none', 'some', 'pair'))


def _p(name):
    return {'type': 'param', 'name': name, 'name_free': False}


def _d(name, *args):
    return {'type': 'data', 'name': name, 'args': list(args)}


PRELUDE = [
    {'name': 'list', 'parameters': [_p('α')], 'alternatives': [
        {'constructor': 'nil', 'args': []},
        {'constructor': 'cons', 'args': [_p('α'), _d('list', _p('α'))]}]},
    {'name': 'option', 'parameters': [_p('α')], 'alternatives': [
        {'constructor': 'none', 'args': []}, {'constructor': 'some', 'args': [_p('α')]}]},
    {'name': 'pair', 'parameters': [_p('α'), _p('β')], 'alternatives': [
        {'constructor': 'pair', 'args': [_p('α'), _p('β')]}]},
    {'name': 'std::error', 'parameters': [], 'alternatives': [
        {'constructor': 'std::fail', 'args': []},
        {'constructor': 'std::poisoned', 'args': [_d('std::error')]},
        {'constructor': 'std::closed', 'args': []}, {'constructor': 'std::dropped', 'args': []},
        {'constructor': 'std::aborted', 'args': []}]},
    {'name': 'std::outcome', 'parameters': [], 'alternatives': [
        {'constructor': 'std::done', 'args': []},
        {'constructor': 'std::failed', 'args': [_d('std::error')]}]},
]
OUTCOME = mk('data', 'std::outcome', ())


def malformed(what):
    return Reject('§1', 'not a program in the neutral form: ' + what)


def text(x, what):
    if not isinstance(x, str) or not x:
        raise malformed('%s has no name' % what)
    return x


def items(node, key, needed=False):
    """The list under a key; a missing one is empty, unless a declaration needs it."""
    if not isinstance(node, dict):
        raise malformed('something that has "%s" is not an object' % key)
    x = node.get(key)
    if x is None and not needed:
        return []
    if not isinstance(x, list):
        raise malformed('"%s" is not a list' % key)
    return x


def unqualified(name, what):
    if '::' in name:
        raise Reject('§1.1', '%s %s has a qualified name' % (what, name))
    return name


def sccs(nodes, edges):
    """Strongly connected components; returns node -> number of its component."""
    index, low, comp, stack, on = {}, {}, {}, [], set()
    count = [0, 0]
    for root in nodes:
        if root in index:
            continue
        work = [(root, iter(edges.get(root, ())))]
        index[root] = low[root] = count[0]
        count[0] += 1
        stack.append(root)
        on.add(root)
        while work:
            v, it = work[-1]
            for w in it:
                if w not in index:
                    index[w] = low[w] = count[0]
                    count[0] += 1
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
                    while True:
                        w = stack.pop()
                        on.discard(w)
                        comp[w] = count[1]
                        if w == v:
                            break
                    count[1] += 1
    return comp


# --------------------------------------------------------------- declarations

class Data(object):
    def __init__(self, name, params):
        self.name = name
        self.params = params
        self.cons = []           # (constructor or constant, argument types), in order


class Callable(object):
    """A declared predicate, table or procedure: signature and clauses."""

    def __init__(self, kind, name, sig, clauses):
        self.kind = kind
        self.name = name
        self.sig = sig           # (mode, type); the mode 'prom' for a promise
        self.clauses = clauses
        self.params = []
        for _, t in sig:
            for p in params_of(t):
                if p not in self.params:
                    self.params.append(p)


class Decls(object):
    def __init__(self, program):
        if not isinstance(program, dict):
            raise malformed('the file is not an object')
        self.program = program
        self.data = {}
        self.cons = {}           # constructor or constant -> (Data, argument types)
        self.ext = {}            # channel -> its type
        self.preds = {}
        self.tables = {}
        self.procs = {}
        self.symbols = {}        # constants, constructors, channels, predicates, procedures
        self._name_free = {}
        self.read_data()
        self.read_ext()
        self.read_callables()
        self.dependencies()

    # names (1.1)

    def check_qualified(self, name, what):
        parts = name.split('::')
        if len(parts) > 2 or not all(parts):
            raise Reject('§1.1', '%s %s: a qualified name has exactly two parts' % (what, name))
        if len(parts) == 2 and parts[0] in RESERVED_NAMESPACES:
            raise Reject('§1.1', '%s %s is declared in a reserved namespace' % (what, name))

    def declare(self, name, what):
        """A constant, constructor, predicate, table or procedure of the program."""
        self.check_qualified(name, what)
        if name in RESERVED_WORDS:
            raise Reject('§1.1', '%s %s has a reserved name' % (what, name))
        if name in PRELUDE_SYMBOLS:
            raise Reject('§1.1', '%s %s has a name of the prelude' % (what, name))
        self.symbol(name, what)

    def symbol(self, name, what):
        if name in self.symbols:
            raise Reject('§1.1', '%s %s is declared already, as %s' % (what, name, self.symbols[name]))
        self.symbols[name] = what

    # types as they are written

    def read_type(self, node, scope, later=None):
        """A value type. `scope` is the set of parameters that may occur in it, or None for
        any. The conditions that types be name-free are checked at once, or put into `later`."""
        if not isinstance(node, dict):
            raise malformed('a type is not an object')
        kind = node.get('type')
        if kind in ('int', 'rat', 'string'):
            return mk(kind)
        if kind == 'param':
            name = unqualified(text(node.get('name'), 'a type parameter'), 'the type parameter')
            t = param(name, node.get('name_free', False))
            if scope is not None and t not in scope:
                raise Reject('§1.9', 'the type parameter %s is not in scope here' % show(t)
                             if scope else 'the type parameter %s stands where a type must be closed' % show(t))
            return t
        if kind == 'data':
            name = text(node.get('name'), 'a data type')
            d = self.data.get(name)
            if d is None:
                raise Reject('§1.2', 'the data type %s is not declared' % name)
            args = tuple(self.read_type(a, scope, later) for a in items(node, 'args'))
            if len(args) != len(d.params):
                raise Reject('§1.9', '%s takes %d type arguments, not %d' % (name, len(d.params), len(args)))
            for p, a in zip(d.params, args):
                if p.name[1]:
                    self.need_name_free(a, later, '§1.9', 'the marked parameter of %s stands for %s, '
                                        'which is not name-free' % (name, show(a)))
            return mk('data', name, args)
        if kind in CHANNELS:
            payload = self.read_type(node.get('payload'), scope, later)
            proms = [self.read_type(a, scope, later) for a in items(node, 'promises')]
            return mk(kind, None, tuple([payload] + proms))
        if kind == 'fut':
            return mk('fut', None, (self.read_type(node.get('of'), scope, later),))
        if kind == 'set':
            t = self.read_type(node.get('of'), scope, later)
            self.need_name_free(t, later, '§1.2', 'the element type %s of a set is not name-free' % show(t))
            return mk('set', None, (t,))
        if 'promise' in node or kind == 'prom':
            raise Reject('§1.2', 'prom(·) is not a value type')
        raise malformed('unknown type %r' % (kind,))

    def need_name_free(self, t, later, rule, reason):
        if later is not None:
            later.append((t, rule, reason))
        elif not self.name_free(t):
            raise Reject(rule, reason)

    def argument_types(self, t):
        """The constructor argument types of an instance of a data type."""
        d = self.data[t.name]
        sigma = dict(zip(d.params, t.args))
        memo = {}
        return [[subst(a, sigma, memo) for a in args] for _, args in d.cons]

    def name_free(self, t):
        """1.2: no channel, future or unrestricted parameter in t or in an instance reachable
        from it. Unknowns count as name-free, since they can stand for such a type."""
        known = self._name_free.get(t)
        if known is not None:
            return known
        seen, work, result = {t}, [t], True
        while work:
            u = work.pop()
            if self._name_free.get(u) is True:
                continue
            if u.kind in CHANNELS or u.kind == 'fut' or (u.kind == 'param' and not u.name[1]) \
                    or self._name_free.get(u) is False:
                result = False
                break
            following = list(u.args)
            if u.kind == 'data':
                for args in self.argument_types(u):
                    following.extend(args)
            for v in following:
                if v not in seen:
                    seen.add(v)
                    work.append(v)
        if result:
            for u in seen:
                self._name_free[u] = True
        self._name_free[t] = result
        return result

    def inhabited(self, t):
        """1.2, for closed name-free types: a least fixpoint over the reachable instances."""
        if t.kind != 'data':
            return True
        alternatives, work = {}, [t]
        while work:
            u = work.pop()
            if u in alternatives:
                continue
            alternatives[u] = [[a for a in args if a.kind == 'data'] for args in self.argument_types(u)]
            for args in alternatives[u]:
                work.extend(args)
        good, changed = set(), True
        while changed and t not in good:
            changed = False
            for u, alts in alternatives.items():
                if u not in good and any(all(a in good for a in args) for args in alts):
                    good.add(u)
                    changed = True
        return t in good

    # data declarations

    def read_data(self):
        written = []
        for own, declarations in ((False, PRELUDE), (True, items(self.program, 'data'))):
            for node in declarations:
                name = text(node.get('name'), 'a data declaration')
                if own:
                    self.check_qualified(name, 'the data type')
                    if name in RESERVED_TYPES:
                        raise Reject('§1.1', 'the data type %s has the name of a built-in type '
                                     'or of the prelude' % name)
                if name in self.data:
                    raise Reject('§1.6', 'the data type %s is declared twice' % name)
                params = []
                for p in items(node, 'parameters', True):
                    pname = unqualified(text(p.get('name'), 'a type parameter'), 'the type parameter')
                    q = param(pname, p.get('name_free', False))
                    if q in params:
                        raise Reject('§1.9', 'the type parameters of %s are not pairwise distinct' % name)
                    params.append(q)
                self.data[name] = Data(name, tuple(params))
                written.append((own, self.data[name], node))
        later, uses = [], {}
        for own, d, node in written:
            for alt in items(node, 'alternatives', True):
                c = text(alt.get('constructor'), 'an alternative of %s' % d.name)
                args = [self.read_type(a, set(d.params), later) for a in items(alt, 'args')]
                what = 'the constructor' if args else 'the constant'
                if own:
                    self.declare(c, what)
                else:
                    self.symbol(c, what)
                d.cons.append((c, args))
                self.cons[c] = (d, args)
            uses[d.name] = self.data_occurrences(d)
        comp = sccs(list(self.data), {n: [u.name for u in us] for n, us in uses.items()})
        for name, us in uses.items():
            for u in us:
                if comp[u.name] == comp[name]:
                    for a in u.args:
                        if a.kind != 'param':
                            raise Reject('§1.9', 'polymorphic recursion: the declaration of %s uses %s, a member '
                                         'of its own group, at the type argument %s' % (name, u.name, show(a)))
        for t, rule, reason in later:
            self.need_name_free(t, None, rule, reason)

    def data_occurrences(self, d):
        found, seen = [], set()
        work = [a for _, args in d.cons for a in args]
        while work:
            t = work.pop()
            if t in seen:
                continue
            seen.add(t)
            if t.kind == 'data':
                found.append(t)
            work.extend(t.args)
        return found

    # Ext, pred, table, proc

    def read_ext(self):
        for node in items(self.program, 'ext'):
            name = unqualified(text(node.get('name'), 'a channel of Ext'), 'the channel')
            if name in BUILTINS:
                raise Reject('§1.1', 'the channel %s has the name of a built-in' % name)
            self.symbol(name, 'the channel of Ext')
            if items(node, 'promises'):
                raise Reject('§1.2', 'the channel %s of Ext carries capabilities' % name)
            t = self.read_type(node.get('type'), set())
            if not self.name_free(t):
                raise Reject('§1.2', 'the payload type %s of the channel %s is not external: '
                             'it is not name-free' % (show(t), name))
            if not self.inhabited(t):
                raise Reject('§1.2', 'the payload type %s of the channel %s is not external: '
                             'it has no value' % (show(t), name))
            self.ext[name] = mk('ch', None, (t,))

    def read_signature(self, node, kind, name):
        sig = []
        for p in items(node, 'signature', True):
            if not isinstance(p, dict):
                raise malformed('the signature of %s' % name)
            if 'promise' in p:
                if kind != 'proc':
                    raise Reject('§1.3', '%s is a pure predicate and has a promise parameter' % name)
                sig.append(('prom', self.read_type(p['promise'], None)))
                continue
            mode = p.get('mode')
            if mode not in ('+', '-', '−'):
                raise malformed('a parameter of %s has no mode' % name)
            mode = '+' if mode == '+' else '-'
            if kind == 'table' and mode == '+':
                raise Reject('§1.6', 'the table %s has an input column' % name)
            sig.append((mode, self.read_type(p.get('type'), set() if kind == 'table' else None)))
        return sig

    def read_callables(self):
        for key, kind, what, table in (('predicates', 'pred', 'the predicate', self.preds),
                                       ('tables', 'table', 'the table', self.tables),
                                       ('procedures', 'proc', 'the procedure', self.procs)):
            for node in items(self.program, key):
                name = text(node.get('name'), what)
                self.declare(name, what)
                clauses = items(node, 'clauses', kind != 'table')
                table[name] = Callable(kind, name, self.read_signature(node, kind, name), clauses)
                if kind == 'table':
                    if clauses:
                        raise Reject('§1.6', 'the table %s heads a handwritten clause' % name)
                    self.check_rows(table[name], items(node, 'rows', True))
                if kind == 'proc' and len(clauses) != 1:
                    raise Reject('§1.6', 'the procedure %s has %d clauses and not exactly one'
                                 % (name, len(clauses)))

    def check_rows(self, table, rows):
        for row in rows:
            if not isinstance(row, list):
                raise malformed('a row of %s' % table.name)
            if len(row) != len(table.sig):
                raise Reject('§1.6', 'a row of the table %s has %d entries, not %d'
                             % (table.name, len(row), len(table.sig)))
            unit = Unit(self, 'a row of the table %s' % table.name, set())
            for value, (_, t) in zip(row, table.sig):
                if not is_constant(strip(value)):
                    raise Reject('§1.6', 'a row of the table %s holds something that is not a constant' % table.name)
                unit.unify(unit.term(value), t, '§1.6', 'an entry of a row')
            unit.finish()

    # the dependency graph of predicates and procedures (1.9), stratification (1.6)

    def dependencies(self):
        edges, negative = {}, []
        for p in self.preds.values():
            uses = edges[p.name] = []
            for clause in p.clauses:
                for goal in clause_body(clause, list):
                    query = goal.get('query') if isinstance(goal, dict) else None
                    if isinstance(query, dict) and query.get('predicate') in self.preds:
                        uses.append(query['predicate'])
                        if goal.get('goal') != 'call':
                            negative.append((p.name, query['predicate'], goal.get('goal')))
        for q in self.procs.values():
            uses = edges[q.name] = []
            work = [clause_body(c, dict) for c in q.clauses]
            while work:
                node = work.pop()
                if not isinstance(node, dict):
                    continue
                if node.get('process') == 'par':
                    raise Reject('§1.6', 'the body of the procedure %s is not sequential: it contains |' % q.name)
                act = node.get('act')
                if isinstance(act, dict) and act.get('action') in ('call', 'spawn', 'group') \
                        and act.get('procedure') in self.procs:
                    uses.append(act['procedure'])
                for key in ('then', 'else', 'in'):
                    if key in node:
                        work.append(node[key])
        self.edges = edges
        self.group = sccs(list(edges), edges)
        for p, q, form in negative:
            if self.group[p] == self.group[q]:
                raise Reject('§1.6', 'not stratified: %s uses %s, a member of its own group, %s'
                             % (p, q, 'in a negated call' if form == 'not' else 'in an aggregate'))
        size = {}
        for name, number in self.group.items():
            size[number] = size.get(number, 0) + 1
        self.recursive = {n: size[self.group[n]] > 1 or n in edges[n] for n in edges}


def clause_body(clause, kind):
    if not isinstance(clause, dict) or not isinstance(clause.get('body'), kind):
        raise malformed('a clause has no body')
    return clause['body']


# ---------------------------------------------------------------------- terms

INT_LITERAL = re.compile(r'-?(0|[1-9][0-9]*)\Z', re.ASCII)
RAT_LITERAL = re.compile(r'-?(0|[1-9][0-9]*)/[1-9][0-9]*\Z', re.ASCII)


def strip(t):
    """The term without its outer ascriptions, which mean nothing but a type (1.3)."""
    while isinstance(t, dict) and t.get('term') == 'ascription':
        t = t.get('of')
    return t if isinstance(t, dict) else {}


def is_constant(t):
    """A literal of a base type or a nullary constructor; t is stripped."""
    kind = t.get('term')
    return kind in ('int', 'rat', 'string') or (kind == 'con' and not items(t, 'args'))


class Var(object):
    """A bound variable: a value variable or a promise variable, with its type."""
    __slots__ = ('name', 'type', 'promise')

    def __init__(self, name, t, promise=False):
        self.name = name
        self.type = t
        self.promise = promise


class Name(object):
    """A channel or a future, with its type ch(μ) or fut(τ)."""
    __slots__ = ('name', 'type', 'ext')

    def __init__(self, name, t, ext=False):
        self.name = name
        self.type = t
        self.ext = ext


class Scope(object):
    """Γ, Δ and Π at one point of a unit. Binders are resolved by their scope, which is the
    renaming of 2.1; the objects Var and Name are the renamed variables and names."""
    __slots__ = ('vars', 'names', 'ground', 'caps')

    def __init__(self, variables, names, ground, caps):
        self.vars = variables    # spelling -> Var
        self.names = names       # spelling -> Name
        self.ground = ground     # the value variables known to be ground
        self.caps = caps         # Π: Var or Name -> type

    def copy(self):
        return Scope(dict(self.vars), dict(self.names), set(self.ground), dict(self.caps))


class Unit(object):
    """One clause or the initial process: typing, modes, capabilities, and its instances."""

    def __init__(self, decls, title, type_scope, caller=None):
        self.decls = decls
        self.title = title
        self.type_scope = type_scope     # the type parameters that may be written
        self.caller = caller             # the predicate or procedure of the clause
        self.pure = False
        self.unknowns = []
        self.name_free_needs = []        # (type, rule, reason)
        self.recursive_uses = []         # (callee, its type arguments)
        names = {n: Name(n, t, True) for n, t in decls.ext.items()}
        self.scope = Scope({}, names, set(), {})
        self._free_caps = {}

    def reject(self, rule, reason):
        raise Reject(rule, '%s: %s' % (self.title, reason))

    def read_type(self, node):
        try:
            return self.decls.read_type(node, self.type_scope)
        except Reject as r:
            self.reject(r.rule, r.reason)

    # instances

    def unknown(self, where, literal=False):
        v = T('var', None, (), True)
        v.lit = literal
        v.where = where
        self.unknowns.append(v)
        return v

    def instance(self, params, rule, where):
        """An instance substitution (1.9): unknown types, name-free for marked parameters."""
        sigma = {}
        for p in params:
            v = sigma[p] = self.unknown(where)
            if p.name[1]:
                self.name_free_needs.append((v, rule, where))
        return sigma

    def unify(self, a, b, rule, where):
        if not self._unify(a, b):
            self.reject(rule, '%s has the type %s where %s is required' % (where, show(a), show(b)))

    def _unify(self, a, b):
        a, b = find(a), find(b)
        if a is b:
            return True
        if b.kind == 'var' and (a.kind != 'var' or (a.lit and not b.lit)):
            a, b = b, a
        if a.kind == 'var':
            if b.kind == 'var':
                a.ref = b                # b is a literal's if one of them is
                return True
            if a.lit and b is not INT and b is not RAT:
                return False
            if b.open and self.occurs(a, b):
                return False
            a.ref = b
            return True
        if a.kind != b.kind or a.name != b.name or len(a.args) != len(b.args):
            return False
        if not a.open and not b.open:
            return False                 # interned: equal types are one object
        return all(self._unify(x, y) for x, y in zip(a.args, b.args))

    def occurs(self, v, t):
        work, seen = [t], set()
        while work:
            u = find(work.pop())
            if u is v:
                return True
            if u.open and u not in seen:
                seen.add(u)
                work.extend(u.args)
        return False

    def finish(self):
        """2.7: integer literals that may be read at int are; nothing else may be left open.
        Then the conditions on instances that needed the types: marks, and recursive groups."""
        for v in self.unknowns:
            r = find(v)
            if r.kind == 'var' and r.lit:
                r.ref = INT
        memo = {}
        for t, rule, where in self.name_free_needs:
            t = zonk(t, memo)
            if not self.decls.name_free(t):
                self.reject(rule, '%s has no instance: %s, which is not name-free, stands where '
                            'a name-free type is required' % (where, show(t)))
        for v in self.unknowns:
            if find(v).kind == 'var':
                self.reject('§2.7', 'open instance: the type of %s is not determined' % v.where)
        for callee, args in self.recursive_uses:
            for a in args:
                a = zonk(a, memo)
                if a.kind != 'param':
                    self.reject('§1.9', 'polymorphic recursion: it uses %s, a member of its own group, '
                                'at the type argument %s' % (callee, show(a)))

    # terms (2.2)

    def term(self, t, in_set=False):
        """The type of a term; `in_set` for the elements of a set value, which are typed
        without variables."""
        if not isinstance(t, dict):
            raise malformed('a term is not an object')
        kind = t.get('term')
        if kind == 'var':
            name = t.get('name')
            v = self.scope.vars.get(name)
            if in_set:
                self.reject('§1.3', 'the variable %s stands in a set value' % name)
            if v is None:
                self.reject('§2.2 (var)', 'the variable %s is not bound' % name)
            if v.promise:
                self.reject('§1.3', 'the promise variable %s stands where a term is required' % name)
            return v.type
        if kind == 'int':
            value = t.get('value')
            value = str(value) if type(value) is int else value
            if not isinstance(value, str) or not INT_LITERAL.match(value):
                self.reject('§1.2', '%s is not an integer literal' % (value,))
            return self.unknown('the literal %s' % value, True)
        if kind == 'rat':
            value = t.get('value')
            if not isinstance(value, str) or not RAT_LITERAL.match(value):
                self.reject('§1.2', '%s is not a rational literal' % (value,))
            return RAT
        if kind == 'string':
            value = t.get('value')
            if not isinstance(value, str):
                raise malformed('a string without a text')
            if any('\ud800' <= ch <= '\udfff' for ch in value):
                self.reject('§1.2', 'a string holds a surrogate, which is no scalar value')
            return STRING
        if kind == 'con':
            name = t.get('name')
            args = items(t, 'args')
            found = self.decls.cons.get(name)
            if found is None:
                self.reject('§2.2 (con)' if args else '§2.2 (const)', '%s is not declared' % name)
            d, types = found
            if len(args) != len(types):
                self.reject('§2.2 (con)', '%s takes %d arguments, not %d' % (name, len(types), len(args)))
            sigma = self.instance(d.params, '§2.2 (con)' if args else '§2.2 (const)', name)
            for arg, expected in zip(args, types):
                self.unify(self.term(arg, in_set), subst(expected, sigma), '§2.2 (con)', 'an argument of ' + name)
            return mk('data', d.name, tuple(sigma[p] for p in d.params))
        if kind == 'name':
            n = self.name(t)
            return n.type
        if kind == 'end':
            n = self.name(t)
            if n.ext:
                self.reject('§1.3', 'the channel %s of Ext has no ends' % n.name)
            if n.type.kind != 'ch':
                self.reject('§1.3', 'the future %s has no ends' % n.name)
            if t.get('pole') not in ('send', 'receive'):
                raise malformed('an end that is neither the send end nor the receive end')
            return mk('snd' if t['pole'] == 'send' else 'rcv', None, n.type.args)
        if kind == 'set':
            element = self.unknown('a set value')
            self.name_free_needs.append((element, '§2.2 (set)', 'a set value'))
            for v in items(t, 'elements'):
                self.unify(self.term(v, True), element, '§2.2 (set)', 'an element of a set value')
            return mk('set', None, (element,))
        if kind == 'ascription':
            written = self.read_type(t.get('as'))
            self.unify(self.term(t.get('of'), in_set), written, '§2.2 (asc)', 'an ascribed term')
            return written
        if 'capability' in t:
            self.reject('§1.3', 'a write capability stands where a term is required')
        raise malformed('unknown term %r' % (kind,))

    def name(self, t):
        name = t.get('name')
        if self.pure:
            self.reject('§1.4', 'the name %s occurs in a pure goal' % name)
        n = self.scope.names.get(name)
        if n is None:
            self.reject('§1.6', 'the name %s is neither bound nor a channel of Ext' % name)
        return n

    def variables(self, t, out=None):
        """The variables of a term that has been typed."""
        if out is None:
            out = []
        kind = t.get('term')
        if kind == 'var':
            out.append(self.scope.vars[t['name']])
        elif kind == 'con':
            for a in items(t, 'args'):
                self.variables(a, out)
        elif kind == 'ascription':
            self.variables(t['of'], out)
        return out

    def is_ground(self, t):
        return all(v in self.scope.ground for v in self.variables(t))

    def make_ground(self, t):
        self.scope.ground.update(self.variables(t))

    def bind(self, name, t, promise=False, what='a variable'):
        v = Var(unqualified(text(name, what), 'the variable'), t, promise)
        self.scope.vars[name] = v
        return v

    def unify_action(self, node, rule):
        left, right = node.get('left'), node.get('right')
        self.unify(self.term(left), self.term(right), rule, 'the left side of an equation')
        if self.is_ground(left) or self.is_ground(right):
            self.make_ground(left)
            self.make_ground(right)

    # queries (2.3)

    def query(self, node):
        """Checks the arguments and the input modes; returns the signature and the arguments."""
        if not isinstance(node, dict):
            raise malformed('a query is not an object')
        name = node.get('predicate')
        args = items(node, 'args')
        decls = self.decls
        rule = '§2.3 (query)'
        if name in BUILTINS:
            sig, params = BUILTINS[name], None
        else:
            p = decls.preds.get(name) or decls.tables.get(name)
            if p is None:
                if name in decls.procs:
                    self.reject(rule, 'the procedure %s stands where a pure predicate is required' % name)
                self.reject(rule, 'the predicate %s is not declared' % name)
            sig, params = p.sig, p.params
        if len(args) != len(sig):
            self.reject(rule, '%s takes %d arguments, not %d' % (name, len(sig), len(args)))
        if params is None:
            params = []
            for _, t in sig:
                params.extend(q for q in params_of(t) if q not in params)
        sigma = self.instance(params, rule, 'the call of ' + name)
        for arg, (mode, t) in zip(args, sig):
            self.unify(self.term(arg), subst(t, sigma), rule, 'an argument of ' + name)
            if mode == '+' and not self.is_ground(arg):
                self.reject(rule, 'an input argument of %s is not ground' % name)
        self.use(name, decls.preds, sigma, params)
        return sig, args

    def use(self, name, table, sigma, params):
        caller = self.caller
        if caller is not None and name in table and caller.name in table \
                and self.decls.group[name] == self.decls.group[caller.name]:
            self.recursive_uses.append((name, [sigma[p] for p in params]))

    def outputs_ground(self, sig, args):
        for arg, (mode, _) in zip(args, sig):
            if mode == '-':
                self.make_ground(arg)

    # pure goals (2.4)

    def pure_clause(self, clause):
        self.pure = True
        obligations = self.head(clause)
        for goal in clause_body(clause, list):
            if not isinstance(goal, dict):
                raise malformed('a goal is not an object')
            kind = goal.get('goal')
            if kind == 'unify':
                self.unify_action(goal, '§2.4 (p-unify)')
            elif kind == 'call':
                self.outputs_ground(*self.query(goal.get('query')))
            elif kind == 'not':
                _, args = self.query(goal.get('query'))
                for arg in args:
                    if not self.is_ground(arg):
                        self.reject('§2.4 (p-not)', 'an argument of a negated call of %s is not ground'
                                    % goal['query']['predicate'])
            elif kind == 'exists':
                obligations.append(self.bind(goal.get('variable'), self.read_type(goal.get('type'))))
            elif kind == 'aggregate':
                self.aggregate(goal)
            else:
                raise malformed('unknown goal %r' % (kind,))
        self.end(obligations, '§2.4 (p-end)')
        self.finish()

    def head(self, clause):
        """Binds the parameters of a clause; returns the variables that it has to ground."""
        names = items(clause, 'parameters')
        sig = self.caller.sig
        if len(names) != len(sig):
            self.reject('§1.6', 'the head has %d parameters, not %d' % (len(names), len(sig)))
        if len(set(names)) != len(names):
            self.reject('§1.6', 'the head is not linear: its parameters are not pairwise distinct')
        obligations = []
        for name, (mode, t) in zip(names, sig):
            v = self.bind(name, t, mode == 'prom', 'a parameter')
            if mode == 'prom':
                self.scope.caps[v] = t
            elif mode == '+':
                self.scope.ground.add(v)
            else:
                obligations.append(v)
        return obligations

    def end(self, obligations, rule):
        for v in obligations:
            if v not in self.scope.ground:
                self.reject(rule, 'the variable %s is not ground at the end' % v.name)

    def aggregate(self, goal):
        rule = '§2.4 (p-agg)'
        agg = goal.get('aggregate')
        if agg not in ('count', 'sum', 'min', 'max'):
            raise malformed('unknown aggregate %r' % (agg,))
        written = items(goal, 'tuple')
        types = [self.read_type(z.get('type')) for z in written]
        names = [z.get('variable') for z in written]
        if len(set(names)) != len(names):
            self.reject('§1.4', 'the tuple variables of an aggregate are not pairwise distinct')
        outside = self.scope
        self.scope = outside.copy()
        tuple_variables = [self.bind(n, t, False, 'a tuple variable') for n, t in zip(names, types)]
        sig, args = self.query(goal.get('query'))
        used = set()
        for arg in args:
            used.update(self.variables(arg))
        for v in used:
            if v not in tuple_variables and v not in outside.ground:
                self.reject(rule, 'the variable %s of the group of an aggregate is not ground' % v.name)
        self.outputs_ground(sig, args)
        for v in tuple_variables:
            if v not in used:
                self.reject('§1.4', 'the tuple variable %s does not occur in the atom of the aggregate' % v.name)
            if v not in self.scope.ground:
                self.reject(rule, 'the atom of an aggregate does not ground the tuple variable %s' % v.name)
        self.scope = outside
        if agg == 'count':
            result = INT
        elif not types:
            self.reject('§1.4', '%s has no aggregated variable' % agg)
        else:
            result = types[0]
            if agg == 'sum' and result is not INT and result is not RAT:
                self.reject(rule, 'sum is for int and rat and not for %s' % show(result))
            if agg != 'sum' and not self.decls.name_free(result):
                self.reject(rule, '%s needs a name-free type, which %s is not' % (agg, show(result)))
        destination = goal.get('destination')
        self.unify(self.term(destination), result, rule, 'the destination of an aggregate')
        self.make_ground(destination)

    # processes (2.5)

    def procedure_clause(self, clause):
        obligations = self.head(clause)
        self.process(clause_body(clause, dict), obligations)
        self.finish()

    def initial(self, process):
        self.process(process, [])
        self.finish()

    def process(self, p, obligations):
        """Checks a process in the current scope, which is used up. Loops along the
        continuations and calls itself for the branches."""
        while True:
            if not isinstance(p, dict):
                raise malformed('a process is not an object')
            kind = p.get('process')
            if kind == '0' or kind == 0:
                self.end(obligations, '§2.5 (end)')
                for w in self.scope.caps:
                    self.reject('§2.5 (end)', 'the write capability of %s is not used on every path' % w.name)
                return
            if kind == 'act':
                self.action(p.get('act'))
                p = p.get('then')
            elif kind == 'exists':
                self.bind(p.get('variable'), self.read_type(p.get('type')))
                p = p.get('in')
            elif kind == 'new channel':
                self.new_channel(p)
                p = p.get('in')
            elif kind == 'new future':
                name = unqualified(text(p.get('name'), 'a future'), 'the future')
                t = self.read_type(p.get('type'))
                n = self.scope.names[name] = Name(name, mk('fut', None, (t,)))
                self.scope.caps[n] = t
                p = p.get('in')
            elif kind == 'if':
                before = self.scope.copy()
                self.outputs_ground(*self.query(p.get('query')))
                self.process(p.get('then'), obligations)
                self.scope = before
                p = p.get('else')
            elif kind == 'on':
                before = self.scope.copy()
                self.receive(p, '§2.5 (on)')
                self.process(p.get('then'), obligations)
                self.scope = before
                p = p.get('else')
            elif kind == 'par':
                other = self.scope.copy()
                left, right = self.free_caps(p.get('left')), self.free_caps(p.get('right'))
                for w in list(self.scope.caps):
                    spelled = ('variable' if isinstance(w, Var) else 'future', w.name)
                    here = spelled in left and self.resolve(*spelled) is w
                    there = spelled in right and self.resolve(*spelled) is w
                    if here and there:
                        self.reject('§2.5 (par)', 'both components use the write capability of %s' % w.name)
                    del (other if here else self.scope).caps[w]
                self.process(p.get('left'), obligations)
                self.scope = other
                p = p.get('right')
            else:
                raise malformed('unknown process %r' % (kind,))

    def resolve(self, kind, name):
        return (self.scope.vars if kind == 'variable' else self.scope.names).get(name)

    def free_caps(self, p):
        """The spellings of the write capabilities that occur free in a process."""
        if not isinstance(p, dict):
            raise malformed('a process is not an object')
        known = self._free_caps.get(id(p))
        if known is not None:
            return known
        chain, q = [], p
        while isinstance(q, dict) and q.get('process') in ('act', 'exists', 'new channel', 'new future'):
            chain.append(q)
            q = q.get('then' if q['process'] == 'act' else 'in')
        found = set()
        kind = q.get('process') if isinstance(q, dict) else None
        if kind == 'par':
            found = set(self.free_caps(q.get('left')) | self.free_caps(q.get('right')))
        elif kind == 'if':
            found = set(self.free_caps(q.get('then')) | self.free_caps(q.get('else')))
        elif kind == 'on':
            bound = {('variable', v) for v in [q.get('variable')] + items(q, 'promises')}
            found = set((self.free_caps(q.get('then')) - bound) | self.free_caps(q.get('else')))
        for q in reversed(chain):
            kind = q['process']
            if kind == 'exists':
                found.discard(('variable', q.get('variable')))
            elif kind == 'new future' or kind == 'new channel':
                found.discard(('future', q.get('name')))
            else:
                act = q.get('act')
                if not isinstance(act, dict):
                    raise malformed('an action is not an object')
                if act.get('action') in ('receive', 'wait'):
                    for v in [act.get('variable')] + items(act, 'promises'):
                        found.discard(('variable', v))
                mentioned = items(act, 'args') + items(act, 'capabilities') + [act.get('outcome'), act.get('promise')]
                for w in mentioned:
                    if isinstance(w, dict) and 'capability' in w:
                        found.add((w['capability'], w.get('name')))
        self._free_caps[id(p)] = found
        return found

    def new_channel(self, p):
        name = unqualified(text(p.get('name'), 'a channel'), 'the channel')
        payload = self.read_type(p.get('payload'))
        proms = [self.read_type(t) for t in items(p, 'promises')]
        capacity = p.get('capacity')
        if isinstance(capacity, str) and re.match(r'-?[0-9]+\Z', capacity, re.ASCII):
            capacity = int(capacity)
        if type(capacity) is not int:
            raise malformed('the channel %s has no capacity' % name)
        if capacity < 1:
            self.reject('§1.1', 'the capacity %d of the channel %s is not positive' % (capacity, name))
        self.scope.names[name] = Name(name, mk('ch', None, tuple([payload] + proms)))

    def channel(self, k, ends, rule):
        """The message type of a channel position."""
        if not isinstance(k, dict):
            raise malformed('a channel position is empty')
        t = zonk(self.term(k))
        if t.kind not in ends:
            self.reject(rule, 'a term of the type %s stands where %s is required'
                        % (show(t), ' or '.join(e + '(·)' for e in ends)))
        if not self.is_ground(k):
            self.reject(rule, 'the variable in a channel or future position is not ground')
        return t.args

    def receive(self, node, rule):
        mu = self.channel(node.get('channel'), ('ch', 'rcv'), rule)
        proms = items(node, 'promises')
        if len(proms) != len(mu) - 1:
            self.reject(rule, 'a message has %d write capabilities here, and %d are received'
                        % (len(mu) - 1, len(proms)))
        names = [node.get('variable')] + proms
        if len(set(names)) != len(names):
            self.reject('§2.1', 'the binders of a receive are not pairwise distinct')
        self.scope.ground.add(self.bind(names[0], mu[0]))
        for y, t in zip(proms, mu[1:]):
            v = self.bind(y, t, True, 'a promise variable')
            self.scope.caps[v] = t

    def capability(self, w, rule):
        """The write capability that is meant, which has to be in Π."""
        if not isinstance(w, dict) or 'capability' not in w:
            self.reject('§1.3', 'a term stands where a write capability is required')
        kind, name = w['capability'], w.get('name')
        if kind not in ('future', 'variable'):
            raise malformed('unknown capability %r' % (kind,))
        found = self.resolve(kind, name)
        if found is None:
            self.reject(rule, 'there is no write capability %s%s' % (name, '!' if kind == 'future' else ''))
        if found not in self.scope.caps:
            if (found.promise if kind == 'variable' else found.type.kind == 'fut'):
                self.reject(rule, 'the write capability of %s is not there any more: '
                            'it has been used or moved before' % name)
            self.reject(rule, '%s is not a write capability' % name)
        return found

    def take(self, ws, types, rule):
        """Moves pairwise distinct capabilities out of Π."""
        for w, t in zip(ws, types):
            c = self.capability(w, rule)
            self.unify(self.scope.caps[c], t, rule, 'the promise of %s' % c.name)
            del self.scope.caps[c]

    def need_ground(self, t, rule, what):
        if not self.is_ground(t):
            self.reject(rule, '%s is not ground' % what)

    def action(self, a):
        if not isinstance(a, dict):
            raise malformed('an action is not an object')
        kind = a.get('action')
        if kind == 'send':
            rule = '§2.5 (send)'
            mu = self.channel(a.get('channel'), ('ch', 'snd'), rule)
            value, ws = a.get('value'), items(a, 'capabilities')
            self.unify(self.term(value), mu[0], rule, 'the value of a send')
            self.need_ground(value, rule, 'the value of a send')
            if len(ws) != len(mu) - 1:
                self.reject(rule, 'a message has %d write capabilities here, and %d are sent' % (len(mu) - 1, len(ws)))
            self.take(ws, mu[1:], rule)
        elif kind == 'receive':
            self.receive(a, '§2.5 (recv)')
        elif kind == 'unify':
            self.unify_action(a, '§2.5 (unify)')
        elif kind == 'resolve':
            rule = '§2.5 (bind)'
            c = self.capability(a.get('promise'), rule)
            self.unify(self.term(a.get('value')), self.scope.caps[c], rule, 'the value of %s' % c.name)
            self.need_ground(a.get('value'), rule, 'the value of %s' % c.name)
            del self.scope.caps[c]
        elif kind == 'wait':
            t, = self.channel(a.get('future'), ('fut',), '§2.5 (wait)')
            self.scope.ground.add(self.bind(a.get('variable'), t))
        elif kind in ('call', 'spawn', 'group'):
            self.call(a, kind)
        elif kind == 'once':
            self.outputs_ground(*self.query(a.get('query')))
        elif kind == 'all':
            self.collect(a)
        else:
            raise malformed('unknown action %r' % (kind,))

    def call(self, a, kind):
        rule = {'call': '§2.5 (proc)', 'spawn': '§2.5 (spawn)', 'group': '§2.5 (group)'}[kind]
        name = a.get('procedure')
        q = self.decls.procs.get(name)
        if q is None:
            self.reject(rule, 'the procedure %s is not declared' % name)
        args = items(a, 'args')
        if len(args) != len(q.sig):
            self.reject(rule, '%s takes %d arguments, not %d' % (name, len(q.sig), len(args)))
        if kind != 'call' and any(mode == '-' for mode, _ in q.sig):
            self.reject(rule, '%s has an output parameter and cannot be spawned' % name)
        if kind == 'group':
            self.take([a.get('outcome')], [OUTCOME], rule)
        sigma = self.instance(q.params, rule, 'the call of ' + name)
        for e, (mode, t) in zip(args, q.sig):
            t = subst(t, sigma)
            if mode == 'prom':
                self.take([e], [t], rule)
                continue
            if isinstance(e, dict) and 'capability' in e:
                self.reject('§1.3', 'a write capability stands where %s takes a term' % name)
            self.unify(self.term(e), t, rule, 'an argument of ' + name)
            if mode == '+':
                self.need_ground(e, rule, 'an input argument of ' + name)
        for e, (mode, _) in zip(args, q.sig):
            if mode == '-':
                self.make_ground(e)
        self.use(name, self.decls.procs, sigma, q.params)

    def collect(self, a):
        form = a.get('form')
        if form not in ('all', 'tabled all', '@gpu all'):
            raise malformed('unknown form %r' % (form,))
        rule = '§2.5 (all)' if form == 'all' else '§2.5 (gpu)'
        destination, template = a.get('destination'), a.get('template')
        ground = set(self.scope.ground)
        self.outputs_ground(*self.query(a.get('query')))
        element = self.term(template)
        self.need_ground(template, rule, 'the template of %s' % form)
        self.scope.ground = ground
        # set(τ) is a type only for a name-free τ; the destination says so by its own type
        self.unify(self.term(destination), mk('set', None, (element,)), rule, 'the destination of %s' % form)
        self.make_ground(destination)
        if form != 'all':
            name = a['query']['predicate']
            problem = self.decls.flat.problem(name)
            if problem is not None:
                self.reject(rule + ', §3.6', '%s is not GPU-eligible: %s' % (name, problem))


# -------------------------------------------------------- GPU-eligibility (3.6)

class Flat(object):
    """Which predicates are GPU-eligible. The clauses are well-typed when a program is
    accepted, so only the shape of their goals is looked at here."""

    def __init__(self, decls):
        self.decls = decls
        self.known = {}

    def enumeration(self, t):
        return t.kind == 'data' and all(not args for _, args in self.decls.data[t.name].cons)

    def column(self, t):
        return t in BASE or self.enumeration(t)

    def row_type(self, t):
        if params_of(t):
            return False
        if self.column(t):
            return True
        return t.kind == 'data' and all(self.column(a) for args in self.decls.argument_types(t) for a in args)

    def relation(self, mode, t):
        return mode == '+' and t.kind == 'set' and self.row_type(t.args[0])

    def problem(self, name):
        """None if the predicate is GPU-eligible, and otherwise why it is not."""
        if name in self.decls.tables:
            return None
        if name not in self.decls.preds:
            return 'it is a built-in'
        seen, work = {name}, [name]
        while work:
            p = work.pop()
            if p not in self.known:
                self.known[p] = self.not_flat(self.decls.preds[p])
            if self.known[p] is not None:
                return self.known[p] if p == name else 'it reaches %s, and %s' % (p, self.known[p])
            for q in self.decls.edges[p]:
                if q not in seen:
                    seen.add(q)
                    work.append(q)
        return None

    def not_flat(self, p):
        if p.params:
            return 'the signature of %s is not closed' % p.name
        for mode, t in p.sig:
            if mode == '+' and not self.relation(mode, t):
                return 'an input of %s has the type %s, which is no relation' % (p.name, show(t))
        for clause in p.clauses:
            names = items(clause, 'parameters')
            relations = {n: t for n, (mode, t) in zip(names, p.sig) if mode == '+'}
            for goal in clause_body(clause, list):
                problem = self.goal(goal, p, relations)
                if problem is not None:
                    return 'in a clause of %s, %s' % (p.name, problem)
        return None

    def simple(self, t, relations):
        t = strip(t)
        return is_constant(t) or (t.get('term') == 'var' and t.get('name') not in relations)

    def goal(self, goal, p, relations):
        kind = goal.get('goal') if isinstance(goal, dict) else None
        if kind == 'exists':
            relations.pop(goal.get('variable'), None)
            return None
        if kind == 'unify':
            if self.simple(goal.get('left'), relations) and self.simple(goal.get('right'), relations):
                return None
            return 'an equation is not between simple terms'
        if kind == 'aggregate':
            if self.decls.recursive[p.name]:
                return 'an aggregate creates a value in a recursive group'
            if not self.simple(goal.get('destination'), relations):
                return 'the destination of an aggregate is not a simple term'
            inner = dict(relations)
            for z in items(goal, 'tuple'):
                inner.pop(z.get('variable'), None)
            form, problem = self.atom(goal.get('query'), inner)
            if problem is None and form not in ('call', 'member'):
                problem = 'an aggregate ranges over a built-in other than member'
            return problem
        if kind in ('call', 'not'):
            form, problem = self.atom(goal.get('query'), relations)
            if problem is None and kind == 'call' and form == 'computing' and self.decls.recursive[p.name]:
                problem = 'the computing built-in %s creates a value in a recursive group' % goal['query']['predicate']
            return problem
        return 'there is an unknown goal'

    def atom(self, query, relations):
        """The form of an atom, and what is wrong with it."""
        name, args = query.get('predicate'), items(query, 'args')
        if name == 'member' and len(args) == 2:
            pattern, s = strip(args[0]), strip(args[1])
            if s.get('term') != 'var' or s.get('name') not in relations:
                return 'member', 'member ranges over something else than a relation parameter'
            element = relations[s['name']].args[0]
            if self.column(element):
                ok = self.simple(pattern, relations)
            else:
                ok = pattern.get('term') == 'con' and all(self.simple(a, relations) for a in items(pattern, 'args'))
            return 'member', None if ok else 'the first argument of member is not a row pattern'
        if name in BUILTINS:
            sig = BUILTINS[name]
            if all(mode == '+' for mode, _ in sig):
                form = 'test'
            elif all(t in BASE for _, t in sig):
                form = 'computing'
            else:
                return 'other', 'the built-in %s is not between base types' % name
            if all(self.simple(a, relations) for a in args):
                return form, None
            return form, 'an argument of %s is not a simple term' % name
        callee = self.decls.preds.get(name) or self.decls.tables.get(name)
        if callee is None:
            return 'other', '%s is not declared' % name
        for arg, (mode, t) in zip(args, callee.sig):
            if self.relation(mode, t):
                a = strip(arg)
                if a.get('term') != 'var' or a.get('name') not in relations:
                    return 'call', 'a relation argument of %s is not a relation parameter' % name
            elif not self.simple(arg, relations):
                return 'call', 'an argument of %s is not a simple term' % name
        return 'call', None


# --------------------------------------------------------------- whole programs

def check(program):
    """Raises Reject if the program is not accepted."""
    decls = Decls(program)
    decls.flat = Flat(decls)
    for p in list(decls.preds.values()) + list(decls.procs.values()):
        for number, clause in enumerate(p.clauses, 1):
            title = p.name if len(p.clauses) == 1 else '%s, clause %d' % (p.name, number)
            unit = Unit(decls, title, set(p.params), p)
            if p.kind == 'pred':
                unit.pure_clause(clause)
            else:
                unit.procedure_clause(clause)
    if 'main' not in program:
        raise malformed('there is no initial process')
    Unit(decls, 'the initial process', set()).initial(program['main'])


def parse_deep(s):
    """A JSON reader without recursion, for files nested too deeply for the library."""
    token = re.compile(r'\s*(?:([{}\[\],:])|("(?:[^"\\]|\\.)*")|([^\s{}\[\],:"]+))')
    stack, pos, n = [[]], 0, len(s.rstrip())
    while pos < n:
        m = token.match(s, pos)
        if m is None:
            raise ValueError('not JSON')
        pos = m.end()
        mark, string, word = m.groups()
        if mark in ('{', '['):
            stack.append([mark])
        elif mark in ('}', ']'):
            body = stack.pop()
            if not stack or body[0] != {'}': '{', ']': '['}[mark]:
                raise ValueError('not JSON')
            body = body[1:]
            if mark == '}':
                if len(body) % 2:
                    raise ValueError('not JSON')
                value = dict(zip(body[::2], body[1::2]))
            else:
                value = body
            stack[-1].append(value)
        elif mark is None:
            stack[-1].append(json.loads(string or word))
    if len(stack) != 1 or len(stack[0]) != 1:
        raise ValueError('not JSON')
    return stack[0][0]


def read(path):
    with open(path, 'rb') as f:
        s = f.read().decode('utf-8-sig')
    try:
        return json.loads(s)
    except RecursionError:
        return parse_deep(s)


def verdict(path):
    try:
        try:
            program = read(path)
        except OSError as e:
            raise malformed('the file cannot be read (%s)' % e.strerror)
        except ValueError:
            raise malformed('the file is not JSON')
        check(program)
        return 'accept', ''
    except Reject as r:
        return 'reject', '%s: %s' % (r.rule, r.reason)
    except (RecursionError, MemoryError):
        return 'reject', '§1: the program is nested too deeply to be read'
    except Exception as e:               # a shape that FORMAT.md does not have
        if os.environ.get('CHECK_DEBUG'):
            raise
        return 'reject', '§1: not a program in the neutral form (%s: %s)' % (type(e).__name__, e)


def main():
    for path in sys.argv[1:]:
        result, reason = verdict(path)
        name = os.path.splitext(os.path.basename(path))[0]
        reason = re.sub(r'\s+', ' ', reason)
        line = '%s\t%s\t%s' % (name, result, reason)
        sys.stdout.buffer.write(line.encode('utf-8', 'backslashreplace') + b'\n')
        sys.stdout.buffer.flush()


if __name__ == '__main__':
    if len(sys.argv) < 2:
        sys.stderr.write('usage: check.py FILE...\n')
        sys.exit(2)
    sys.setrecursionlimit(1000000)
    threading.stack_size(512 * 1024 * 1024)
    worker = threading.Thread(target=main)
    worker.start()
    worker.join()
