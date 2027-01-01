#!/usr/bin/env python3
"""Decides whether the StreamLog specification v0.13.12 accepts a program.

    python3 check.py FILE...

Each FILE holds one program in the neutral form of FORMAT.md.  For each file one
line is printed: name, tab, `accept` or `reject`, tab, and for a rejection the
rule or paragraph that the program breaks and a short reason.

The order of the work:

  1. names and classes of symbols (1.1), declarations (1.2, 1.6, 1.9), among them
     the recursive groups of data types, name-free and external types;
  2. stratification (1.6);
  3. every clause and the initial process, one unit after another: typing and
     modes (2.2 to 2.5), instances determined (2.7), and the rule on recursive
     groups of predicates and procedures at the instances found (1.9);
  4. GPU-eligibility of the predicates asked by `tabled all` and `@gpu all` (3.6).

Decisions where the specification leaves something open are in NOTES.md.
"""

import json
import os
import re
import sys
import threading


class Reject(Exception):
    """The program is not accepted: `rule` of the specification, and why."""

    def __init__(self, rule, why):
        super().__init__(rule, why)
        self.rule = rule
        self.why = why


# --------------------------------------------------------------------------
# Types are tuples:
#   ('int',) ('rat',) ('string',)
#   ('data', name, (args...))       ('param', name, marked)
#   ('ch' | 'snd' | 'rcv', payload, (promises...))
#   ('fut', t) ('set', t)           ('meta', number)  -- open, in a unit only
# --------------------------------------------------------------------------

INT, RAT, STRING = ('int',), ('rat',), ('string',)
BASE = (INT, RAT, STRING)
CHANNELS = ('ch', 'snd', 'rcv')


def data_type(name, *args):
    return ('data', name, tuple(args))


A, B = ('param', 'α', False), ('param', 'β', False)
NF = ('param', 'α', True)
ERROR, OUTCOME = data_type('std::error'), data_type('std::outcome')

# 1.9, the prelude: name -> (parameters, alternatives in their order)
PRELUDE = {
    'list': ((A,), (('nil', ()), ('cons', (A, data_type('list', A))))),
    'option': ((A,), (('none', ()), ('some', (A,)))),
    'pair': ((A, B), (('pair', (A, B)),)),
    'std::error': ((), (('std::fail', ()), ('std::poisoned', (ERROR,)),
                        ('std::closed', ()), ('std::dropped', ()), ('std::aborted', ()))),
    'std::outcome': ((), (('std::done', ()), ('std::failed', (ERROR,)))),
}

# 1.1
RESERVED_NAMESPACES = {'int', 'rat', 'string', 'ord', 'set', 'list', 'option', 'pair',
                       'ch', 'fut', 'prom', 'std'}
RESERVED_WORDS = {'member', 'tup', 'all', 'tabled', 'once', 'if', 'wait', 'spawn'}
RESERVED_TYPES = {'int', 'rat', 'string', 'set', 'ch', 'snd', 'rcv', 'fut', 'prom',
                  'list', 'option', 'pair'}
PRELUDE_SYMBOLS = {'nil', 'cons', 'none', 'some', 'pair'}


def _builtins():
    """1.8: name -> signature, a tuple of (mode, type)."""
    s = ('set', NF)
    table = {
        'member': '-a +S',
        'int::add': '+i +i -i', 'int::sub': '+i +i -i', 'int::mul': '+i +i -i',
        'int::div': '+i +i -i', 'int::mod': '+i +i -i',
        'rat::add': '+r +r -r', 'rat::sub': '+r +r -r', 'rat::mul': '+r +r -r',
        'rat::div': '+r +r -r', 'rat::make': '+i +i -r', 'rat::num': '+r -i',
        'rat::den': '+r -i', 'rat::of_int': '+i -r', 'rat::floor': '+r -i',
        'ord::lt': '+a +a', 'ord::le': '+a +a', 'ord::eq': '+a +a', 'ord::ne': '+a +a',
        'string::length': '+s -i', 'string::concat': '+s +s -s',
        'string::slice': '+s +i +i -s', 'string::code': '+s +i -i',
        'string::of_code': '+i -s', 'string::of_int': '+i -s', 'string::to_int': '+s -i',
        'set::insert': '+a +S -S', 'set::union': '+S +S -S', 'set::inter': '+S +S -S',
        'set::diff': '+S +S -S', 'set::card': '+S -i', 'set::min': '+S -a',
        'set::max': '+S -a', 'set::to_list': '+S -L',
    }
    letter = {'i': INT, 'r': RAT, 's': STRING, 'a': NF, 'S': s, 'L': data_type('list', NF)}
    return {name: tuple((x[0], letter[x[1]]) for x in text.split())
            for name, text in table.items()}


BUILTINS = _builtins()
TESTS = {name for name, sig in BUILTINS.items() if all(m == '+' for m, _ in sig)}
# 3.6: a built-in other than member with an output, all of whose types are base types
COMPUTING = {name for name, sig in BUILTINS.items()
             if name not in TESTS and all(t in BASE for _, t in sig)}


def show(t):
    """A type as the specification writes it, cut short if it is long."""
    def go(t, depth):
        if depth > 6:
            return '…'
        k = t[0]
        if k == 'data':
            inner = ', '.join(go(a, depth + 1) for a in t[2])
            return t[1] + ('(' + inner + ')' if inner else '')
        if k == 'param':
            return ('⋄' if t[2] else '') + t[1]
        if k in CHANNELS:
            proms = ', '.join('prom(' + go(p, depth + 1) + ')' for p in t[2])
            return k + '(' + go(t[1], depth + 1) + (' ; ' + proms if proms else '') + ')'
        if k in ('fut', 'set'):
            return k + '(' + go(t[1], depth + 1) + ')'
        if k == 'meta':
            return '?'
        return k
    return go(t, 0)


def parts_of(t):
    """All types that occur in t, t included."""
    stack = [t]
    while stack:
        t = stack.pop()
        yield t
        k = t[0]
        if k == 'data':
            stack.extend(t[2])
        elif k in CHANNELS:
            stack.append(t[1])
            stack.extend(t[2])
        elif k in ('fut', 'set'):
            stack.append(t[1])


def substitute(t, sigma):
    k = t[0]
    if k == 'param':
        return sigma.get(t, t)
    if k == 'data':
        return ('data', t[1], tuple(substitute(a, sigma) for a in t[2])) if t[2] else t
    if k in CHANNELS:
        return (k, substitute(t[1], sigma), tuple(substitute(p, sigma) for p in t[2]))
    if k in ('fut', 'set'):
        return (k, substitute(t[1], sigma))
    return t


# --------------------------------------------------------------------------
# Reading the neutral form
# --------------------------------------------------------------------------

def malformed(what):
    return Reject('§1', 'not a program of the abstract syntax: ' + what)


def need(x, key):
    if not isinstance(x, dict) or key not in x:
        raise malformed('"%s" is missing' % key)
    return x[key]


def listing(x, key, optional=True):
    v = x.get(key) if isinstance(x, dict) else None
    if v is None:
        if optional and isinstance(x, dict):
            return []
        raise malformed('"%s" is missing' % key)
    if not isinstance(v, list):
        raise malformed('"%s" is not a list' % key)
    return v


def name_of(x, key='name'):
    v = need(x, key) if isinstance(x, dict) else x
    if not isinstance(v, str) or not v:
        raise malformed('a name is missing')
    return v


def read_type(t):
    k = need(t, 'type')
    if k in ('int', 'rat', 'string'):
        return (k,)
    if k == 'data':
        return ('data', name_of(t), tuple(read_type(a) for a in listing(t, 'args')))
    if k == 'param':
        return ('param', name_of(t), bool(t.get('name_free', False)))
    if k in CHANNELS:
        return (k, read_type(need(t, 'payload')),
                tuple(read_type(p) for p in listing(t, 'promises')))
    if k in ('fut', 'set'):
        return (k, read_type(need(t, 'of')))
    raise malformed('unknown type %r' % (k,))


def read_signature(x, promises_allowed, what):
    """A tuple of (mode, type), with the mode 'prom' for a promise parameter."""
    sig = []
    for p in listing(x, 'signature'):
        if isinstance(p, dict) and 'promise' in p:
            if not promises_allowed:
                raise Reject('§1.3', '%s has a promise parameter' % what)
            sig.append(('prom', read_type(p['promise'])))
            continue
        mode = need(p, 'mode')
        if mode == '−':
            mode = '-'
        if mode not in ('+', '-'):
            raise malformed('unknown mode %r' % (mode,))
        sig.append((mode, read_type(need(p, 'type'))))
    return tuple(sig)


INTEGER = re.compile(r'-?(0|[1-9][0-9]*)\Z')
RATIONAL = re.compile(r'-?(0|[1-9][0-9]*)/[1-9][0-9]*\Z')


def check_literal(t):
    """1.2, base types; gives the type of the literal, None for an integer literal."""
    k, v = t['term'], need(t, 'value')
    if k == 'string':
        if not isinstance(v, str):
            raise malformed('a string literal without a text')
        if any('\ud800' <= ch <= '\udfff' for ch in v):
            raise Reject('§1.2', 'a string is a sequence of Unicode scalar values, without surrogates')
        return STRING
    if isinstance(v, int) and not isinstance(v, bool):
        v = str(v)
    if not isinstance(v, str):
        raise malformed('a numeral without a text')
    if k == 'int':
        if not INTEGER.match(v):
            raise Reject('§1.2', '%s is not an integer literal' % v[:40])
        return None
    if not (RATIONAL.match(v) or INTEGER.match(v)):
        raise Reject('§1.2', '%s is not a rational literal' % v[:40])
    return RAT


def strip(t):
    """The term without its ascriptions: (t : τ) is the term t (1.3)."""
    while isinstance(t, dict) and t.get('term') == 'ascription':
        t = need(t, 'of')
    return t


def split_name(name):
    parts = name.split('::')
    if len(parts) > 2 or not all(parts):
        raise Reject('§1.1', '%s is not a name: a qualified name has exactly two parts' % name)
    return parts


def check_plain(name, what):
    """Variables, type parameters, channel and future names are never qualified."""
    if '::' in name:
        raise Reject('§1.1', '%s %s has a qualified name' % (what, name))


# --------------------------------------------------------------------------
# Graphs
# --------------------------------------------------------------------------

def components(graph):
    """Strongly connected components: node -> number of its component (Tarjan)."""
    index, low, comp, on, stack = {}, {}, {}, set(), []
    for root in graph:
        if root in index:
            continue
        index[root] = low[root] = len(index)
        stack.append(root)
        on.add(root)
        work = [(root, iter(graph[root]))]
        while work:
            node, succ = work[-1]
            for m in succ:
                if m not in graph:
                    continue
                if m not in index:
                    index[m] = low[m] = len(index)
                    stack.append(m)
                    on.add(m)
                    work.append((m, iter(graph[m])))
                    break
                if m in on:
                    low[node] = min(low[node], index[m])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[node])
                if low[node] == index[node]:
                    while True:
                        m = stack.pop()
                        on.discard(m)
                        comp[m] = index[node]
                        if m == node:
                            break
    return comp


def goal_queries(goals):
    """(query, negative) for every atom of a pure goal."""
    for g in goals:
        k = need(g, 'goal')
        if k == 'call':
            yield need(g, 'query'), False
        elif k in ('not', 'aggregate'):
            yield need(g, 'query'), True


def called_procedures(p):
    """The procedures that occur in a process, as a call, spawned or in a group."""
    stack = [p]
    while stack:
        p = stack.pop()
        k = need(p, 'process')
        if k == 'act':
            act = need(p, 'act')
            if need(act, 'action') in ('call', 'spawn', 'group'):
                yield name_of(act, 'procedure')
            stack.append(need(p, 'then'))
        elif k in ('if', 'on'):
            stack.append(need(p, 'then'))
            stack.append(need(p, 'else'))
        elif k == 'par':
            stack.append(need(p, 'left'))
            stack.append(need(p, 'right'))
        elif k != '0':
            stack.append(need(p, 'in'))


def free_capabilities(p):
    """fwc of 3.3 together with the free promise variables, as (kind, name)."""
    found = set()

    def note(w, bound):
        if isinstance(w, dict) and 'capability' in w:
            key = (w['capability'], w.get('name'))
            if key not in bound:
                found.add(key)

    stack = [(p, frozenset())]
    while stack:
        p, bound = stack.pop()
        k = need(p, 'process')
        if k == 'act':
            act = need(p, 'act')
            a = need(act, 'action')
            if a == 'resolve':
                note(act.get('promise'), bound)
            elif a == 'group':
                note(act.get('outcome'), bound)
            for w in listing(act, 'args') + listing(act, 'capabilities'):
                note(w, bound)
            if a == 'receive':
                bound = bound | {('variable', x) for x in
                                 [act.get('variable')] + listing(act, 'promises')}
            elif a == 'wait':
                bound = bound | {('variable', act.get('variable'))}
            stack.append((need(p, 'then'), bound))
        elif k == 'if':
            stack.append((need(p, 'then'), bound))
            stack.append((need(p, 'else'), bound))
        elif k == 'on':
            inner = bound | {('variable', x) for x in
                             [p.get('variable')] + listing(p, 'promises')}
            stack.append((need(p, 'then'), inner))
            stack.append((need(p, 'else'), bound))
        elif k == 'par':
            stack.append((need(p, 'left'), bound))
            stack.append((need(p, 'right'), bound))
        elif k in ('new channel', 'new future'):
            stack.append((need(p, 'in'), bound | {('future', p.get('name'))}))
        elif k == 'exists':
            stack.append((need(p, 'in'), bound | {('variable', p.get('variable'))}))
    return found


# --------------------------------------------------------------------------
# The program
# --------------------------------------------------------------------------

class Predicate:
    """A `pred`, a `table` or a built-in."""

    def __init__(self, name, sig, kind, clauses=()):
        self.name, self.sig, self.kind, self.clauses = name, sig, kind, clauses
        self.params = sorted({p for _, t in sig for p in parts_of(t) if p[0] == 'param'})


class Procedure:
    def __init__(self, name, sig, clauses):
        self.name, self.sig, self.clauses = name, sig, clauses
        self.params = sorted({p for _, t in sig for p in parts_of(t) if p[0] == 'param'})


class Program:
    def __init__(self, source):
        if not isinstance(source, dict):
            raise malformed('the file does not hold an object')
        self.source = source
        self.data = dict(PRELUDE)
        self.constructors = {}      # name -> (data type, argument types)
        self.symbols = {}           # name -> class, for the disjointness of 1.1
        self.ext = {}               # channel -> payload type
        self.predicates = {name: Predicate(name, sig, 'built-in') for name, sig in BUILTINS.items()}
        self.procedures = {}
        self.bulk = []              # predicates asked by tabled all and @gpu all
        self.flat_memo = {}

    def check(self):
        self.declare()
        self.check_data()
        self.check_signatures()
        self.check_stratified()
        for p in self.predicates.values():
            for clause in p.clauses:
                PureClause(self, p, clause).check()
        for q in self.procedures.values():
            ProcedureClause(self, q).check()
        InitialProcess(self, need(self.source, 'main')).check()
        for form, p in self.bulk:
            self.check_eligible(form, p)

    # -- 1.1: names ---------------------------------------------------------

    def claim(self, name, kind):
        """Declare `name` as a symbol of the class `kind`."""
        parts = split_name(name)
        if kind == 'channel':
            check_plain(name, 'the channel')
        if len(parts) == 2 and parts[0] in RESERVED_NAMESPACES:
            raise Reject('§1.1', '%s is in a reserved namespace and cannot be declared' % name)
        if kind != 'channel' and name in RESERVED_WORDS:
            raise Reject('§1.1', '%s is a reserved word and not the name of a %s' % (name, kind))
        if name == 'member':
            raise Reject('§1.1', 'member is a built-in predicate and cannot be declared')
        if name in PRELUDE_SYMBOLS:
            raise Reject('§1.1, §1.9', '%s belongs to the prelude and cannot be declared' % name)
        if name in self.symbols:
            raise Reject('§1.1', '%s is declared twice, as a %s and as a %s'
                         % (name, self.symbols[name], kind))
        self.symbols[name] = kind

    def declare(self):
        s = self.source
        for name, (params, alternatives) in PRELUDE.items():
            for g, args in alternatives:
                self.constructors[g] = (name, args)
        for d in listing(s, 'data'):
            name = name_of(d)
            parts = split_name(name)
            if name in RESERVED_TYPES:
                raise Reject('§1.1', '%s is reserved as the name of a data type' % name)
            if len(parts) == 2 and parts[0] in RESERVED_NAMESPACES:
                raise Reject('§1.1', '%s is in a reserved namespace and cannot be declared' % name)
            if name in self.data:
                raise Reject('§1.1', 'the data type %s is declared twice' % name)
            params = []
            for p in listing(d, 'parameters'):
                params.append(('param', name_of(p), bool(need(p, 'name_free'))))
                check_plain(params[-1][1], 'the type parameter')
            if len(set(params)) != len(params):
                raise Reject('§1.9', 'the type parameters of %s are not pairwise distinct' % name)
            alternatives = []
            for a in listing(d, 'alternatives', optional=False):
                g = name_of(a, 'constructor')
                args = tuple(read_type(t) for t in listing(a, 'args'))
                self.claim(g, 'constructor' if args else 'constant')
                self.constructors[g] = (name, args)
                alternatives.append((g, args))
            self.data[name] = (tuple(params), tuple(alternatives))
        for e in listing(s, 'ext'):
            name = name_of(e)
            self.claim(name, 'channel')
            if listing(e, 'promises'):
                raise Reject('§1.2', 'the channel %s of Ext carries capabilities' % name)
            self.ext[name] = read_type(need(e, 'type'))
        for p in listing(s, 'predicates'):
            name = name_of(p)
            self.claim(name, 'predicate')
            sig = read_signature(p, False, 'the predicate ' + name)
            self.predicates[name] = Predicate(name, sig, 'pred', listing(p, 'clauses'))
        for p in listing(s, 'tables'):
            name = name_of(p)
            self.claim(name, 'predicate')
            if listing(p, 'clauses'):
                raise Reject('§1.6', 'the table %s heads a handwritten clause' % name)
            sig = read_signature(p, False, 'the table ' + name)
            self.predicates[name] = Predicate(name, sig, 'table')
            self.predicates[name].rows = listing(p, 'rows')
        for q in listing(s, 'procedures'):
            name = name_of(q)
            self.claim(name, 'procedure')
            sig = read_signature(q, True, name)
            self.procedures[name] = Procedure(name, sig, listing(q, 'clauses'))

    # -- 1.2, 1.9: types ------------------------------------------------------

    def check_exists(self, t, where):
        """Every data type in t is declared and has the right number of arguments."""
        for u in parts_of(t):
            if u[0] == 'data':
                if u[1] not in self.data:
                    raise Reject('§1.2', 'the type %s in %s is not declared' % (u[1], where))
                if len(self.data[u[1]][0]) != len(u[2]):
                    raise Reject('§1.9', 'the type %s in %s has %d arguments and not %d'
                                 % (u[1], where, len(u[2]), len(self.data[u[1]][0])))

    def name_free(self, t):
        """1.2; for a type whose data types are declared and whose groups are checked."""
        for u in parts_of(t):
            k = u[0]
            if k in CHANNELS or k == 'fut' or (k == 'param' and not u[2]):
                return False
            if k == 'data' and u[1] in self.with_names:
                return False
        return True

    def check_type(self, t, scope, where):
        """t is a type (1.2, 1.9), and its parameters are among those of `scope`."""
        self.check_exists(t, where)
        for u in parts_of(t):
            if u[0] == 'param' and u not in scope:
                if scope:
                    raise Reject('§1.9', 'the type parameter %s is not in scope in %s' % (show(u), where))
                raise Reject('§1.9', 'a type in %s is not closed: %s' % (where, show(t)))
            if u[0] == 'set' and not self.name_free(u[1]):
                raise Reject('§1.2', '%s in %s is not a type: the elements are not of a name-free type'
                             % (show(u), where))
            if u[0] == 'data':
                for p, a in zip(self.data[u[1]][0], u[2]):
                    if p[2] and not self.name_free(a):
                        raise Reject('§1.9', '%s in %s is not a type: %s is put for the name-free '
                                     'parameter %s' % (show(u), where, show(a), show(p)))

    def check_data(self):
        graph = {}
        for name, (params, alternatives) in self.data.items():
            uses = set()
            for g, args in alternatives:
                for t in args:
                    self.check_exists(t, 'the declaration of ' + name)
                    uses.update(u[1] for u in parts_of(t) if u[0] == 'data')
            graph[name] = uses
        group = components(graph)
        for name, (params, alternatives) in self.data.items():
            for g, args in alternatives:
                for t in args:
                    for u in parts_of(t):
                        if u[0] == 'param' and u not in params:
                            raise Reject('§1.9', '%s is not a parameter of the data type %s'
                                         % (show(u), name))
                        if u[0] == 'data' and group[u[1]] == group[name]:
                            for a in u[2]:
                                if a not in params:
                                    raise Reject('§1.9, no polymorphic recursion',
                                                 'the data type %s uses %s of its own group at %s'
                                                 % (name, u[1], show(a)))
        # the data types with a channel or a future in them or in what they reach
        self.with_names = {name for name, (_, alternatives) in self.data.items()
                           for _, args in alternatives for t in args for u in parts_of(t)
                           if u[0] in CHANNELS or u[0] == 'fut'}
        todo = list(self.with_names)
        users = {}
        for name, uses in graph.items():
            for u in uses:
                users.setdefault(u, []).append(name)
        while todo:
            for name in users.get(todo.pop(), ()):
                if name not in self.with_names:
                    self.with_names.add(name)
                    todo.append(name)
        for name, (params, alternatives) in self.data.items():
            for g, args in alternatives:
                for t in args:
                    self.check_type(t, params, 'the declaration of ' + name)

    def inhabited(self, t):
        """1.2, for a closed name-free type: the least set."""
        value = {}

        def look(t, env):
            k = t[0]
            if k == 'param':
                return env[t]
            if k == 'data':
                key = (t[1], tuple(look(a, env) for a in t[2]))
                if key not in value:
                    value[key] = False
                return value[key]
            return True

        while True:
            answer, before = look(t, {}), dict(value)
            for name, args in list(value):
                params, alternatives = self.data[name]
                env = dict(zip(params, args))
                if any([all([look(a, env) for a in types]) for _, types in alternatives]):
                    value[(name, args)] = True
            if value == before:
                return answer

    def check_signatures(self):
        for name, t in self.ext.items():
            where = 'the type of the channel %s of Ext' % name
            self.check_type(t, (), where)
            if not self.name_free(t):
                raise Reject('§1.6, §1.2', '%s is not external: %s is not name-free' % (where, show(t)))
            if not self.inhabited(t):
                raise Reject('§1.6, §1.2', '%s is not external: %s is not inhabited' % (where, show(t)))
        for p in self.predicates.values():
            if p.kind == 'built-in':
                continue
            where = 'the signature of ' + p.name
            for mode, t in p.sig:
                self.check_type(t, () if p.kind == 'table' else p.params, where)
                if p.kind == 'table' and mode != '-':
                    raise Reject('§1.6', 'the table %s has a column with the mode +' % p.name)
            for x in p.params:
                check_plain(x[1], 'the type parameter')
            if p.kind == 'table':
                for row in p.rows:
                    self.check_row(p, row)
        for q in self.procedures.values():
            for _, t in q.sig:
                self.check_type(t, q.params, 'the signature of ' + q.name)
            for x in q.params:
                check_plain(x[1], 'the type parameter')
            if len(q.clauses) != 1:
                raise Reject('§1.6', 'the procedure %s has %d clauses and not exactly one'
                             % (q.name, len(q.clauses)))

    def check_row(self, p, row):
        if not isinstance(row, list):
            raise malformed('a row of %s is not a list' % p.name)
        if len(row) != len(p.sig):
            raise Reject('§1.6', 'a row of the table %s has %d values for %d columns'
                         % (p.name, len(row), len(p.sig)))
        unit = Unit(self, (), 'a row of the table ' + p.name)
        for v, (_, t) in zip(row, p.sig):
            c = strip(v)
            k = need(c, 'term')
            if k not in ('int', 'rat', 'string') and not (k == 'con' and not listing(c, 'args')):
                raise Reject('§1.6', 'a row of the table %s holds something that is not a constant' % p.name)
            unit.expect(unit.infer(v, {}, {}), t, '§1.6', 'a value')
        unit.finish()

    # -- 1.6: stratification, and the groups of 1.9 ----------------------------

    def check_stratified(self):
        graph, negative = {}, []
        for p in self.predicates.values():
            if p.kind != 'pred':
                continue
            uses = graph[p.name] = set()
            for clause in p.clauses:
                for query, neg in goal_queries(listing(clause, 'body')):
                    callee = name_of(query, 'predicate')
                    uses.add(callee)
                    if neg:
                        negative.append((p.name, callee))
        self.uses = graph
        self.group = components(graph)
        for p, callee in negative:
            if callee in self.group and self.group[callee] == self.group[p]:
                raise Reject('§1.6, stratification',
                             '%s uses %s, a member of its own group, negatively' % (p, callee))
        graph = {}
        for q in self.procedures.values():
            graph[q.name] = {callee for clause in q.clauses
                             for callee in called_procedures(need(clause, 'body'))}
        self.procedure_group = components(graph)

    # -- 3.6: GPU-eligibility ---------------------------------------------------

    def is_enumeration(self, t):
        return t[0] == 'data' and all(not args for _, args in self.data[t[1]][1])

    def is_record(self, t):
        if t[0] != 'data':
            return False
        params, alternatives = self.data[t[1]]
        sigma = dict(zip(params, t[2]))
        for _, args in alternatives:
            for a in args:
                a = substitute(a, sigma)
                if a not in BASE and not self.is_enumeration(a):
                    return False
        return True

    def is_row_type(self, t):
        return t in BASE or self.is_enumeration(t) or self.is_record(t)

    def is_relation(self, mode, t):
        return mode == '+' and t[0] == 'set' and self.is_row_type(t[1])

    def check_eligible(self, form, name):
        p = self.predicates[name]
        if p.kind == 'table':
            return
        if p.kind == 'built-in':
            raise Reject('§3.6, (gpu)', '%s over the built-in %s, which is not GPU-eligible' % (form, name))
        seen, todo = {name}, [name]
        while todo:
            n = todo.pop()
            if n not in self.flat_memo:
                self.flat_memo[n] = self.why_not_flat(self.predicates[n])
            if self.flat_memo[n]:
                raise Reject('§3.6, (gpu)', '%s over %s, which is not GPU-eligible: in %s, %s'
                             % (form, name, n, self.flat_memo[n]))
            for m in self.uses[n]:
                if self.predicates[m].kind == 'pred' and m not in seen:
                    seen.add(m)
                    todo.append(m)

    def why_not_flat(self, p):
        """None if the clauses of p and its signature are as 3.6 asks; else a reason."""
        if p.params:
            return 'the signature is not closed'
        for mode, t in p.sig:
            if mode == '+' and not self.is_relation(mode, t):
                return 'an input position of type %s is not a relation position' % show(t)
        recursive = p.name in self.uses[p.name] or any(
            m != p.name and self.group[m] == self.group[p.name] for m in self.group)
        for clause in p.clauses:
            relation = {}           # variable -> element type of a relation parameter, or None
            for x, (mode, t) in zip(clause['parameters'], p.sig):
                relation[x] = t[1] if mode == '+' else None
            for g in clause['body']:
                why = self.why_not_flat_goal(g, relation, recursive)
                if why:
                    return why
        return None

    def why_not_flat_goal(self, g, relation, recursive):
        k = g['goal']

        def simple(t, env):
            t = strip(t)
            if t['term'] == 'var':
                return env[t['name']] is None
            return t['term'] in ('int', 'rat', 'string') or (t['term'] == 'con' and not t.get('args'))

        def relation_of(t, env):
            t = strip(t)
            return env[t['name']] if t['term'] == 'var' else None

        def atom(query, env):
            """(number of the form in 3.6, None) or (None, reason)."""
            name, args = query['predicate'], query['args']
            callee = self.predicates[name]
            if name == 'member':
                element = relation_of(args[1], env)
                if element is None:
                    return None, 'member reads something that is not a relation parameter'
                if element in BASE or self.is_enumeration(element):
                    return (4, None) if simple(args[0], env) else \
                        (None, 'the pattern of member is not a simple term')
                t = strip(args[0])
                if t['term'] == 'con' and all(simple(a, env) for a in t['args']):
                    return 4, None
                return None, 'the pattern of member at the record type %s is not a constructor ' \
                             'of simple terms' % show(element)
            if callee.kind == 'built-in':
                if name not in TESTS and name not in COMPUTING:
                    return None, '%s is neither a test nor a computing built-in' % name
                if not all(simple(a, env) for a in args):
                    return None, 'an argument of %s is not a simple term' % name
                return (3 if name in TESTS else 5), None
            for a, (mode, t) in zip(args, callee.sig):
                if callee.kind == 'pred' and self.is_relation(mode, t):
                    if relation_of(a, env) is None:
                        return None, 'a relation position of %s does not hold a relation parameter' % name
                elif not simple(a, env):
                    return None, 'an argument of %s is not a simple term' % name
            return 2, None

        if k == 'exists':
            relation[g['variable']] = None
            return None
        if k == 'unify':
            if simple(g['left'], relation) and simple(g['right'], relation):
                return None
            return 'an equation is not between simple terms'
        if k in ('call', 'not'):
            form, why = atom(g['query'], relation)
            if why:
                return why
            if k == 'call' and form == 5 and recursive:
                return '%s computes a value in a recursive group' % g['query']['predicate']
            return None
        inner = dict(relation)
        for z in g['tuple']:
            inner[z['variable']] = None
        form, why = atom(g['query'], inner)
        if why:
            return why
        if form not in (2, 4):
            return 'an aggregate ranges over the built-in %s' % g['query']['predicate']
        if not simple(g['destination'], relation):
            return 'the destination of an aggregate is not a simple term'
        if recursive:
            return 'an aggregate creates a value in a recursive group'
        return None


# --------------------------------------------------------------------------
# Units (2.7): one clause or the initial process
# --------------------------------------------------------------------------

class Variable:
    """A variable of Γ (kind 'value') or of Π (kind 'promise'); identity is the object."""
    __slots__ = ('name', 'type', 'kind')

    def __init__(self, name, type_, kind='value'):
        self.name, self.type, self.kind = name, type_, kind


class Name:
    """A name of Δ: a channel, a future, or a channel of Ext."""
    __slots__ = ('name', 'type', 'kind')

    def __init__(self, name, type_, kind):
        self.name, self.type, self.kind = name, type_, kind


class Unit:
    """Typing by equations between types, with open types for the instances."""

    def __init__(self, program, scope, where):
        self.program, self.scope, self.where = program, scope, where
        self.bound = []             # meta number -> type or None
        self.numeric = set()        # open types that must be int or rat
        self.marked = []            # (type, where) that must be name-free
        self.instances = []         # (types, what) that must be determined
        self.group_uses = []        # (callee, types put for its parameters)

    def reject(self, rule, why):
        raise Reject(rule, 'in %s: %s' % (self.where, why))

    # -- equations ------------------------------------------------------------

    def fresh(self):
        self.bound.append(None)
        return ('meta', len(self.bound) - 1)

    def head(self, t):
        path = []
        while t[0] == 'meta' and self.bound[t[1]] is not None:
            path.append(t[1])
            t = self.bound[t[1]]
        for n in path[:-1]:
            self.bound[n] = t
        return t

    def resolve(self, t):
        t = self.head(t)
        k = t[0]
        if k == 'data':
            return ('data', t[1], tuple(self.resolve(a) for a in t[2])) if t[2] else t
        if k in CHANNELS:
            return (k, self.resolve(t[1]), tuple(self.resolve(p) for p in t[2]))
        if k in ('fut', 'set'):
            return (k, self.resolve(t[1]))
        return t

    def occurs(self, meta, t):
        stack = [t]
        while stack:
            t = self.head(stack.pop())
            if t == meta:
                return True
            if t[0] == 'data':
                stack.extend(t[2])
            elif t[0] in CHANNELS:
                stack.append(t[1])
                stack.extend(t[2])
            elif t[0] in ('fut', 'set'):
                stack.append(t[1])
        return False

    def unify(self, a, b):
        a, b = self.head(a), self.head(b)
        if a == b:
            return True
        if b[0] == 'meta' and a[0] != 'meta':
            a, b = b, a
        if a[0] == 'meta':
            if a[1] in self.numeric:
                if b[0] == 'meta':
                    self.numeric.add(b[1])
                elif b not in (INT, RAT):
                    return False
            elif b[0] != 'meta' and self.occurs(a, b):
                return False
            self.bound[a[1]] = b
            return True
        if a[0] != b[0]:
            return False
        if a[0] == 'data':
            return a[1] == b[1] and len(a[2]) == len(b[2]) and \
                all([self.unify(x, y) for x, y in zip(a[2], b[2])])
        if a[0] in CHANNELS:
            return len(a[2]) == len(b[2]) and self.unify(a[1], b[1]) and \
                all([self.unify(x, y) for x, y in zip(a[2], b[2])])
        if a[0] in ('fut', 'set'):
            return self.unify(a[1], b[1])
        return False

    def expect(self, found, wanted, rule, what):
        if not self.unify(found, wanted):
            self.reject(rule, '%s has the type %s where %s is needed'
                        % (what, self.show(found), self.show(wanted)))

    def show(self, t):
        t = self.resolve(t)
        if t[0] == 'meta' and t[1] in self.numeric:
            return 'int or rat'
        return show(t)

    def instance(self, params, what):
        """An instance substitution with an open type for each parameter (1.9)."""
        sigma = {p: self.fresh() for p in params}
        for p, t in sigma.items():
            if p[2]:
                self.marked.append((t, what))
        if sigma:
            self.instances.append((tuple(sigma.values()), what))
        return sigma

    def written(self, source, what):
        """A type written in the unit: in a binder or in an ascription."""
        t = read_type(source)
        self.program.check_type(t, self.scope, '%s, %s' % (self.where, what))
        return t

    def finish(self):
        """2.7, and the side conditions on the instances."""
        for n in range(len(self.bound)):
            t = self.head(('meta', n))
            if t[0] == 'meta' and t[1] in self.numeric:
                self.bound[t[1]] = INT          # the reading of integer literals
        memo = {}

        def facts(t):
            """(an open type occurs in t, t is name-free as far as it is known)"""
            t = self.head(t)
            if id(t) in memo:
                return memo[id(t)]
            k = t[0]
            if k == 'meta':
                found = True, True
            elif k == 'data':
                inner = [facts(a) for a in t[2]]
                found = any(o for o, _ in inner), (
                    t[1] not in self.program.with_names and all(f for _, f in inner))
            elif k in CHANNELS:
                found = any([facts(u)[0] for u in (t[1],) + t[2]]), False
            elif k == 'fut':
                found = facts(t[1])[0], False
            elif k == 'set':
                found = facts(t[1])
            else:
                found = False, k != 'param' or t[2]
            memo[id(t)] = found     # t lives as long as the unit: it hangs on a list of it
            return found

        for t, what in self.marked:
            open_, free = facts(t)
            if not free and not open_:
                self.reject('§1.9, §2.3', '%s is used at %s, which is not name-free' % (what, self.show(t)))
        for types, what in self.instances:
            if any(facts(t)[0] for t in types):
                self.reject('§2.7', 'open instance: nothing determines the type of %s' % what)
        for callee, types in self.group_uses:
            for t in types:
                t = self.resolve(t)
                if t[0] != 'param':
                    self.reject('§1.9, no polymorphic recursion',
                                '%s of the same group is used at %s' % (callee, show(t)))

    # -- terms (2.2) --------------------------------------------------------------

    names_allowed = True

    def infer(self, t, variables, names):
        k = need(t, 'term')
        if k == 'var':
            x = name_of(t)
            v = variables.get(x)
            if v is None:
                self.reject('§2.2, (var)', 'the variable %s is not bound here' % x)
            if v.kind != 'value':
                self.reject('§2.1', 'the promise variable %s stands where a term is needed' % x)
            return v.type
        if k in ('int', 'rat', 'string'):
            found = check_literal(t)
            if found is None:
                found = self.fresh()
                self.numeric.add(found[1])
            return found
        if k == 'con':
            g = name_of(t)
            args = listing(t, 'args')
            if g not in self.program.constructors:
                self.reject('§2.2, (con)', '%s is not a declared constant or constructor' % g)
            owner, types = self.program.constructors[g]
            if len(args) != len(types):
                self.reject('§2.2, (con)', '%s has %d arguments and not %d' % (g, len(args), len(types)))
            params = self.program.data[owner][0]
            sigma = self.instance(params, g)
            for a, wanted in zip(args, types):
                self.expect(self.infer(a, variables, names), substitute(wanted, sigma),
                            '§2.2, (con)', 'an argument of ' + g)
            return ('data', owner, tuple(sigma[p] for p in params))
        if k in ('name', 'end'):
            c = name_of(t)
            if not self.names_allowed:
                self.reject('§1.4', 'the name %s stands in a pure goal' % c)
            n = names.get(c)
            if n is None:
                self.reject('§2.2, (chan)', 'the name %s is neither bound here nor in Ext' % c)
            if k == 'name':
                return n.type
            pole = need(t, 'pole')
            if pole not in ('send', 'receive'):
                raise malformed('unknown pole %r' % (pole,))
            if n.kind != 'channel':
                self.reject('§1.3', 'an end is written for %s, which is %s' % (
                    c, 'a channel of Ext' if n.kind == 'ext' else 'a future'))
            return ('snd' if pole == 'send' else 'rcv', n.type[1], n.type[2])
        if k == 'set':
            element = self.fresh()
            self.marked.append((element, 'the element type of a set'))
            self.instances.append(((element,), 'the elements of a set'))
            for v in listing(t, 'elements', optional=False):
                if any(True for _ in self.variables_in(v)):
                    self.reject('§1.3', 'a set value has a variable in it')
                self.expect(self.infer(v, {}, names), element, '§2.2, (set)', 'an element of a set')
            return ('set', element)
        if k == 'ascription':
            stated = self.written(need(t, 'as'), 'an ascription')
            self.expect(self.infer(need(t, 'of'), variables, names), stated, '§2.2, (asc)', 'an ascribed term')
            return stated
        if k == 'tuple':
            self.reject('§1.3', 'a tuple is not a term of a program')
        raise malformed('unknown term %r' % (k,))

    def variables_in(self, t):
        """The names of the variables of a term."""
        stack = [t]
        while stack:
            t = stack.pop()
            k = need(t, 'term')
            if k == 'var':
                yield name_of(t)
            elif k == 'con':
                stack.extend(listing(t, 'args'))
            elif k == 'ascription':
                stack.append(need(t, 'of'))
            elif k == 'set':
                stack.extend(listing(t, 'elements'))

    def ground(self, t, variables, grounded):
        return all(variables[x] in grounded for x in self.variables_in(t))

    def mark(self, t, variables, grounded):
        for x in self.variables_in(t):
            grounded.add(variables[x])

    # -- queries (2.3) --------------------------------------------------------------

    def query(self, source, variables, names, grounded):
        """Checks the query and gives the terms that success grounds."""
        name = name_of(source, 'predicate')
        args = listing(source, 'args')
        p = self.program.predicates.get(name)
        if p is None:
            self.reject('§2.3, (query)', '%s is not a predicate' % name)
        if len(args) != len(p.sig):
            self.reject('§2.3, (query)', '%s has %d arguments and not %d' % (name, len(args), len(p.sig)))
        for a in args:
            if isinstance(a, dict) and 'capability' in a:
                self.reject('§1.3', 'a write capability is passed to the predicate %s' % name)
        sigma = self.instance(p.params, name)
        for i, (a, (_, t)) in enumerate(zip(args, p.sig)):
            self.expect(self.infer(a, variables, names), substitute(t, sigma),
                        '§2.3, (query)', 'argument %d of %s' % (i + 1, name))
        for i, (a, (mode, _)) in enumerate(zip(args, p.sig)):
            if mode == '+' and not self.ground(a, variables, grounded):
                self.reject('§2.3, (query)', 'the input argument %d of %s is not ground' % (i + 1, name))
        self.note_predicate(name, tuple(sigma.values()))
        return [a for a, (mode, _) in zip(args, p.sig) if mode == '-']

    def note_predicate(self, name, types):
        pass

    # -- heads ------------------------------------------------------------------------

    def parameters(self, clause, sig):
        """Variables, ground variables, obligations and promises of a clause head."""
        names = listing(clause, 'parameters')
        if len(names) != len(sig):
            self.reject('§1.6', 'the head has %d parameters and the signature %d' % (len(names), len(sig)))
        for x in names:
            check_plain(name_of(x), 'the variable')
        if len(set(names)) != len(names):
            self.reject('§1.6, §2.1', 'the head is not linear')
        variables, grounded, owed, promises = {}, set(), [], {}
        for x, (mode, t) in zip(names, sig):
            v = variables[x] = Variable(x, t, 'promise' if mode == 'prom' else 'value')
            if mode == 'prom':
                promises[v] = t
            elif mode == '+':
                grounded.add(v)
            else:
                owed.append(v)
        return variables, grounded, owed, promises

    def check_owed(self, owed, grounded, rule):
        for v in owed:
            if v not in grounded:
                self.reject(rule, '%s is not ground when the body ends' % v.name)


class PureClause(Unit):
    """2.4"""
    names_allowed = False

    def __init__(self, program, predicate, clause):
        super().__init__(program, predicate.params, 'a clause of ' + predicate.name)
        self.predicate, self.clause = predicate, clause

    def note_predicate(self, name, types):
        group = self.program.group
        if name in group and group[name] == group[self.predicate.name]:
            self.group_uses.append((name, types))

    def check(self):
        variables, grounded, owed, _ = self.parameters(self.clause, self.predicate.sig)
        for g in listing(self.clause, 'body'):
            k = need(g, 'goal')
            if k == 'exists':
                x = name_of(g, 'variable')
                check_plain(x, 'the variable')
                v = variables[x] = Variable(x, self.written(need(g, 'type'), 'the type of ' + x))
                owed.append(v)
            elif k == 'unify':
                left, right = need(g, 'left'), need(g, 'right')
                self.expect(self.infer(right, variables, {}), self.infer(left, variables, {}),
                            '§2.4, (p-unify)', 'the right side of an equation')
                if self.ground(left, variables, grounded) or self.ground(right, variables, grounded):
                    self.mark(left, variables, grounded)
                    self.mark(right, variables, grounded)
            elif k == 'call':
                for a in self.query(need(g, 'query'), variables, {}, grounded):
                    self.mark(a, variables, grounded)
            elif k == 'not':
                q = need(g, 'query')
                self.query(q, variables, {}, grounded)
                for a in listing(q, 'args'):
                    if not self.ground(a, variables, grounded):
                        self.reject('§2.4, (p-not)', 'an argument of the negated call of %s is not ground'
                                    % q['predicate'])
            elif k == 'aggregate':
                self.aggregate(g, variables, grounded)
            else:
                raise malformed('unknown goal %r' % (k,))
        self.check_owed(owed, grounded, '§2.4, (p-end)')
        self.finish()

    def aggregate(self, g, variables, grounded):
        agg = need(g, 'aggregate')
        if agg not in ('count', 'sum', 'min', 'max'):
            raise malformed('unknown aggregate %r' % (agg,))
        inner, tuple_ = dict(variables), []
        for z in listing(g, 'tuple'):
            x = name_of(z, 'variable')
            check_plain(x, 'the variable')
            tuple_.append(Variable(x, self.written(need(z, 'type'), 'the type of ' + x)))
        if len({v.name for v in tuple_}) != len(tuple_):
            self.reject('§1.4', 'the tuple variables of an aggregate are not pairwise distinct')
        for v in tuple_:
            inner[v.name] = v
        query = need(g, 'query')
        args = listing(query, 'args')
        for a in args:
            if isinstance(a, dict) and 'capability' in a:
                self.reject('§1.3', 'a write capability is passed to a predicate')
        outputs = self.query(query, inner, {}, grounded)
        occurring = {inner[x] for a in args for x in self.variables_in(a)}
        for v in occurring:
            if v not in tuple_ and v not in grounded:
                self.reject('§2.4, (p-agg)', 'the group variable %s is not ground before the aggregate' % v.name)
        after = {inner[x] for a in outputs for x in self.variables_in(a)}
        for v in tuple_:
            if v not in occurring:
                self.reject('§1.4, (p-agg)', 'the tuple variable %s does not occur in the atom' % v.name)
            if v not in after:
                self.reject('§2.4, (p-agg)', 'the atom does not ground the tuple variable %s' % v.name)
        if agg == 'count':
            result = INT
        else:
            if not tuple_:
                self.reject('§1.4', '%s has no aggregated variable' % agg)
            result = tuple_[0].type
            if agg == 'sum' and result not in (INT, RAT):
                self.reject('§2.4, (p-agg)', 'sum is not defined at %s' % show(result))
            if agg != 'sum' and not self.program.name_free(result):
                self.reject('§2.4, (p-agg)', '%s is not defined at %s, which is not name-free' % (agg, show(result)))
        t = need(g, 'destination')
        self.expect(self.infer(t, variables, {}), result, '§2.4, (p-agg)', 'the destination of an aggregate')
        self.mark(t, variables, grounded)


class ProcessUnit(Unit):
    """2.5"""
    sequential = False

    def ext_names(self):
        return {c: Name(c, ('ch', t, ()), 'ext') for c, t in self.program.ext.items()}

    def value_type(self, k, names, variables, grounded, rule):
        """The type of a channel or future position; only a name or a variable stands there."""
        if need(k, 'term') not in ('name', 'end', 'var'):
            self.reject('§1.5', 'a channel or future position holds neither a name nor a variable')
        t = self.infer(k, variables, names)
        if not self.ground(k, variables, grounded):
            self.reject(rule, 'the variable %s at the channel or future position is not ground' % k['name'])
        return t

    def channel(self, k, names, variables, grounded, end, rule):
        t = self.value_type(k, names, variables, grounded, rule)
        if t[0] not in ('ch', end):
            self.reject(rule, '%s %s on %s of the type %s' % (
                'a send' if end == 'snd' else 'a receive', 'is asked', k['name'], show(t)))
        return t

    def capability(self, w, names, variables, rule):
        """The entry of Π that a write capability stands for."""
        if not isinstance(w, dict) or 'capability' not in w:
            self.reject('§1.3', 'a term stands where a write capability is needed')
        x = name_of(w)
        if w['capability'] == 'future':
            n = names.get(x)
            if n is None or n.kind != 'future':
                self.reject(rule, '%s! is not the capability of a future bound here' % x)
            return n
        if w['capability'] == 'variable':
            v = variables.get(x)
            if v is None:
                self.reject(rule, 'the promise variable %s is not bound here' % x)
            if v.kind != 'promise':
                self.reject(rule, '%s is a value variable and not a write capability' % x)
            return v
        raise malformed('unknown capability %r' % (w['capability'],))

    def take(self, w, names, variables, promises, rule):
        """Removes the capability from Π and gives its type."""
        entry = self.capability(w, names, variables, rule)
        if entry not in promises:
            self.reject(rule, 'the capability %s is used a second time on one path' % entry.name)
        return promises.pop(entry)

    def receive(self, source, channel, variables, grounded, promises, rule):
        """Binds the variables of a receive, in place."""
        x = name_of(source, 'variable')
        ys = [name_of(y) for y in listing(source, 'promises')]
        for y in [x] + ys:
            check_plain(y, 'the variable')
        if len(set([x] + ys)) != len(ys) + 1:
            self.reject('§2.1', 'the binders of a receive are not pairwise distinct')
        if len(ys) != len(channel[2]):
            self.reject(rule, 'a message of %s carries %d capabilities and not %d'
                        % (show(channel), len(channel[2]), len(ys)))
        variables[x] = v = Variable(x, channel[1])
        grounded.add(v)
        for y, t in zip(ys, channel[2]):
            variables[y] = v = Variable(y, t, 'promise')
            promises[v] = t

    def call(self, act, names, variables, grounded, promises, rule, moved):
        """(proc), and with `moved` (spawn): checks the actuals; gives the output terms."""
        name = name_of(act, 'procedure')
        args = listing(act, 'args')
        q = self.program.procedures.get(name)
        if q is None:
            self.reject(rule, '%s is not a procedure' % name)
        if len(args) != len(q.sig):
            self.reject(rule, '%s has %d arguments and not %d' % (name, len(args), len(q.sig)))
        if moved and any(mode == '-' for mode, _ in q.sig):
            self.reject(rule, '%s has an output parameter and cannot be spawned' % name)
        sigma = self.instance(q.params, name)
        outputs = []
        for i, (e, (mode, t)) in enumerate(zip(args, q.sig)):
            what = 'argument %d of %s' % (i + 1, name)
            t = substitute(t, sigma)
            if mode == 'prom':
                self.expect(self.take(e, names, variables, promises, rule), t, rule, what)
                continue
            if isinstance(e, dict) and 'capability' in e:
                self.reject('§1.3', 'a write capability stands at a value position of %s' % name)
            self.expect(self.infer(e, variables, names), t, rule, what)
            if mode == '+':
                if not self.ground(e, variables, grounded):
                    self.reject(rule, 'the input %s is not ground' % what)
            else:
                outputs.append(e)
        self.note_procedure(name, tuple(sigma.values()))
        return outputs

    def note_procedure(self, name, types):
        pass

    def process(self, p, names, variables, grounded, promises, owed):
        """O;Γ;Δ;Π ⊢ P; the contexts are changed in place, so a branch gets copies."""
        while True:
            k = need(p, 'process')
            if k == '0':
                for entry in promises:
                    self.reject('§2.5, (end)', 'the capability %s is not used on a path that ends' % entry.name)
                self.check_owed(owed, grounded, '§2.5, (end)')
                return
            if k == 'act':
                self.action(need(p, 'act'), names, variables, grounded, promises)
                p = need(p, 'then')
            elif k == 'if':
                outputs = self.query(need(p, 'query'), variables, names, grounded)
                after = set(grounded)
                for a in outputs:
                    self.mark(a, variables, after)
                self.process(need(p, 'then'), dict(names), dict(variables), after, dict(promises), owed)
                p = need(p, 'else')
            elif k == 'on':
                channel = self.channel(need(p, 'channel'), names, variables, grounded, 'rcv', '§2.5, (on)')
                inner, after, owned = dict(variables), set(grounded), dict(promises)
                self.receive(p, channel, inner, after, owned, '§2.5, (on)')
                self.process(need(p, 'then'), dict(names), inner, after, owned, owed)
                p = need(p, 'else')
            elif k == 'par':
                if self.sequential:
                    self.reject('§1.6', 'the body of a procedure contains a parallel composition')
                left = set()
                for kind, x in free_capabilities(need(p, 'left')):
                    left.add(names.get(x) if kind == 'future' else variables.get(x))
                owned = {w: t for w, t in promises.items() if w in left}
                self.process(p['left'], dict(names), dict(variables), set(grounded), owned, owed)
                for w in left:
                    promises.pop(w, None)
                p = need(p, 'right')
            elif k == 'new channel':
                c = name_of(p)
                check_plain(c, 'the channel')
                payload = self.written(need(p, 'payload'), 'the type of the channel ' + c)
                proms = tuple(self.written(t, 'the type of the channel ' + c) for t in listing(p, 'promises'))
                capacity = need(p, 'capacity')
                if isinstance(capacity, str) and re.match(r'-?[0-9]+\Z', capacity):
                    capacity = int(capacity)
                if isinstance(capacity, bool) or not isinstance(capacity, int) or capacity < 1:
                    self.reject('§1.1', 'the capacity of the channel %s is not a positive number' % c)
                names[c] = Name(c, ('ch', payload, proms), 'channel')
                p = need(p, 'in')
            elif k == 'new future':
                f = name_of(p)
                check_plain(f, 'the future')
                t = self.written(need(p, 'type'), 'the type of the future ' + f)
                names[f] = n = Name(f, ('fut', t), 'future')
                promises[n] = t
                p = need(p, 'in')
            elif k == 'exists':
                x = name_of(p, 'variable')
                check_plain(x, 'the variable')
                variables[x] = Variable(x, self.written(need(p, 'type'), 'the type of ' + x))
                p = need(p, 'in')
            else:
                raise malformed('unknown process %r' % (k,))

    def action(self, act, names, variables, grounded, promises):
        k = need(act, 'action')
        if k == 'send':
            rule = '§2.5, (send)'
            channel = self.channel(need(act, 'channel'), names, variables, grounded, 'snd', rule)
            value = need(act, 'value')
            self.expect(self.infer(value, variables, names), channel[1], rule, 'the value sent')
            if not self.ground(value, variables, grounded):
                self.reject(rule, 'the value sent is not ground')
            ws = listing(act, 'capabilities')
            if len(ws) != len(channel[2]):
                self.reject(rule, 'a message of %s carries %d capabilities and not %d'
                            % (show(channel), len(channel[2]), len(ws)))
            for w, t in zip(ws, channel[2]):
                self.expect(self.take(w, names, variables, promises, rule), t, rule, 'a capability sent')
        elif k == 'receive':
            rule = '§2.5, (recv)'
            channel = self.channel(need(act, 'channel'), names, variables, grounded, 'rcv', rule)
            self.receive(act, channel, variables, grounded, promises, rule)
        elif k == 'unify':
            left, right = need(act, 'left'), need(act, 'right')
            self.expect(self.infer(right, variables, names), self.infer(left, variables, names),
                        '§2.5, (unify)', 'the right side of an equation')
            if self.ground(left, variables, grounded) or self.ground(right, variables, grounded):
                self.mark(left, variables, grounded)
                self.mark(right, variables, grounded)
        elif k == 'resolve':
            rule = '§2.5, (bind)'
            t = self.take(need(act, 'promise'), names, variables, promises, rule)
            value = need(act, 'value')
            self.expect(self.infer(value, variables, names), t, rule, 'the value of a future')
            if not self.ground(value, variables, grounded):
                self.reject(rule, 'the value of a future is not ground')
        elif k == 'wait':
            rule = '§2.5, (wait)'
            f = need(act, 'future')
            t = self.value_type(f, names, variables, grounded, rule)
            if t[0] != 'fut':
                self.reject(rule, 'a wait is asked on %s of the type %s' % (f['name'], show(t)))
            x = name_of(act, 'variable')
            check_plain(x, 'the variable')
            variables[x] = v = Variable(x, t[1])
            grounded.add(v)
        elif k == 'call':
            for e in self.call(act, names, variables, grounded, promises, '§2.5, (proc)', False):
                self.mark(e, variables, grounded)
        elif k == 'spawn':
            self.call(act, names, variables, grounded, promises, '§2.5, (spawn)', True)
        elif k == 'group':
            rule = '§2.5, (group)'
            t = self.take(need(act, 'outcome'), names, variables, promises, rule)
            self.expect(t, OUTCOME, rule, 'the outcome of a group')
            self.call(act, names, variables, grounded, promises, rule, True)
        elif k == 'once':
            for a in self.query(need(act, 'query'), variables, names, grounded):
                self.mark(a, variables, grounded)
        elif k == 'all':
            self.collect(act, names, variables, grounded)
        else:
            raise malformed('unknown action %r' % (k,))

    def collect(self, act, names, variables, grounded):
        form = need(act, 'form')
        if form not in ('all', 'tabled all', '@gpu all'):
            raise malformed('unknown form %r' % (form,))
        rule = '§2.5, (all)' if form == 'all' else '§2.5, (gpu)'
        query = need(act, 'query')
        after = set(grounded)
        for a in self.query(query, variables, names, grounded):
            self.mark(a, variables, after)
        template, d = need(act, 'template'), need(act, 'destination')
        t = self.infer(template, variables, names)
        if not self.ground(template, variables, after):
            self.reject(rule, 'the template is not ground in every answer')
        self.expect(self.infer(d, variables, names), ('set', t), rule, 'the destination')
        self.mark(d, variables, grounded)
        if form != 'all':
            self.program.bulk.append((form, query['predicate']))


class ProcedureClause(ProcessUnit):
    sequential = True

    def __init__(self, program, procedure):
        super().__init__(program, procedure.params, 'the clause of ' + procedure.name)
        self.procedure = procedure

    def note_procedure(self, name, types):
        group = self.program.procedure_group
        if group[name] == group[self.procedure.name]:
            self.group_uses.append((name, types))

    def check(self):
        clause = self.procedure.clauses[0]
        variables, grounded, owed, promises = self.parameters(clause, self.procedure.sig)
        self.process(need(clause, 'body'), self.ext_names(), variables, grounded, promises, owed)
        self.finish()


class InitialProcess(ProcessUnit):
    def __init__(self, program, process):
        super().__init__(program, (), 'the initial process')
        self.source = process

    def check(self):
        self.process(self.source, self.ext_names(), {}, set(), {}, [])
        self.finish()


# --------------------------------------------------------------------------

def verdict(path):
    """('accept', '') or ('reject', reason); never an exception."""
    try:
        with open(path, 'rb') as f:
            source = json.loads(f.read().decode('utf-8-sig'))
    except OSError as e:
        return 'reject', 'the file cannot be read: %s' % e.strerror
    except (ValueError, RecursionError) as e:
        return 'reject', '§1: not a program: the file does not hold JSON (%s)' % type(e).__name__
    try:
        Program(source).check()
        return 'accept', ''
    except Reject as e:
        return 'reject', '%s: %s' % (e.rule, e.why)
    except Exception as e:
        if os.environ.get('CHECK_DEBUG'):
            raise
        return 'reject', '§1: not a program of the abstract syntax (%s: %s)' % (type(e).__name__, e)


def main():
    sys.stdout.reconfigure(encoding='utf-8', errors='backslashreplace')
    for path in sys.argv[1:]:
        name = os.path.splitext(os.path.basename(path))[0]
        answer, reason = verdict(path)
        reason = ' '.join(reason.split())
        print('%s\t%s\t%s' % (name, answer, reason), flush=True)


if __name__ == '__main__':
    # room for programs that are nested deeply; the limits depend on the platform
    sys.setrecursionlimit(1000000)
    for megabytes in (512, 64, 16):
        try:
            threading.stack_size(megabytes * 1024 * 1024)
            break
        except (ValueError, RuntimeError):
            pass
    thread = threading.Thread(target=main)
    thread.start()
    thread.join()
