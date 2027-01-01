#!/usr/bin/env python3
"""check.py FILE... - decides for programs in the neutral form of FORMAT.md
whether a checker would accept or reject them.  The assumptions behind the
rules are in NOTES.md; the numbers A1, A2, ... in the comments refer to them."""

import json
import os
import re
import sys
import threading


class Reject(Exception):
    pass


def fail(msg):
    raise Reject(msg)


# ---------------------------------------------------------------- types
# ('int',) ('rat',) ('string',) ('data', name, args) ('param', name)
# ('ch'|'snd'|'rcv', payload, promises) ('fut', t) ('set', t), or a TV

INT, RAT, STR = ('int',), ('rat',), ('string',)


class TV:
    """A type variable of the inference. kind: None (must be determined),
    'num' (a whole-number literal: int or rat, int by default), 'wild' (a type
    this program does not know; it fits everything)."""
    __slots__ = ('ref', 'kind')

    def __init__(self, kind=None):
        self.ref = None
        self.kind = kind


def find(t):
    while isinstance(t, TV) and t.ref is not None:
        t = t.ref
    return t


def parts(t):
    k = t[0]
    if k == 'data':
        return t[2]
    if k in ('ch', 'snd', 'rcv'):
        return (t[1],) + tuple(t[2])
    if k in ('fut', 'set'):
        return (t[1],)
    return ()


def show(t):
    t = find(t)
    if isinstance(t, TV):
        return {'num': 'number', 'wild': '?', None: '_'}[t.kind]
    k = t[0]
    if k == 'param':
        return t[1]
    if k == 'data':
        return t[1] + ('(' + ', '.join(map(show, t[2])) + ')' if t[2] else '')
    if k in ('ch', 'snd', 'rcv'):
        ps = ''.join('; prom(' + show(p) + ')' for p in t[2])
        return k + '(' + show(t[1]) + ps + ')'
    if k in ('fut', 'set'):
        return k + '(' + show(t[1]) + ')'
    return k


def occurs(v, t):
    t = find(t)
    if t is v:
        return True
    return not isinstance(t, TV) and any(occurs(v, p) for p in parts(t))


def loosen(t):
    t = find(t)
    if isinstance(t, TV):
        if t.kind is None:
            t.kind = 'wild'
    else:
        for p in parts(t):
            loosen(p)


def unify(a, b, what='types'):
    a, b = find(a), find(b)
    if a is b:
        return
    if isinstance(b, TV) and not isinstance(a, TV):
        a, b = b, a
    if isinstance(a, TV):
        if isinstance(b, TV):
            if a.kind == 'num' or b.kind == 'wild':
                a, b = b, a
            # a is now the looser one and points to b
            if a.kind == 'wild' and b.kind is None:
                b.kind = 'wild'
            a.ref = b
            return
        if a.kind == 'num' and b not in (INT, RAT):
            fail('type error in %s: number against %s' % (what, show(b)))
        if occurs(a, b):
            fail('type error in %s: infinite type' % what)
        if a.kind == 'wild':
            loosen(b)
        a.ref = b
        return
    pa, pb = parts(a), parts(b)
    if a[0] != b[0] or len(pa) != len(pb) or \
            (a[0] in ('data', 'param') and a[1] != b[1]):
        fail('type error in %s: %s against %s' % (what, show(a), show(b)))
    for x, y in zip(pa, pb):
        unify(x, y, what)


def subst(t, m):
    if isinstance(t, TV):
        return t
    k = t[0]
    if k == 'param':
        return m.get(t[1], t)
    if k == 'data':
        return (k, t[1], tuple(subst(x, m) for x in t[2]))
    if k in ('ch', 'snd', 'rcv'):
        return (k, subst(t[1], m), tuple(subst(x, m) for x in t[2]))
    if k in ('fut', 'set'):
        return (k, subst(t[1], m))
    return t


# ---------------------------------------------------------------- prelude

A, B = ('param', 'a'), ('param', 'b')
LIST_A = ('data', 'list', (A,))
SET_A = ('set', A)


class Data:
    def __init__(self, name, params, alts, soft=False):
        self.name = name          # params: list of (name, name_free)
        self.params = params
        self.alts = alts          # list of (constructor, arg types)
        self.soft = soft          # a guess: a declaration may replace it


def prelude():
    return [
        Data('list', [('a', False)], [('nil', []), ('cons', [A, LIST_A])]),
        Data('pair', [('a', False), ('b', False)], [('pair', [A, B])]),
        Data('std::outcome', [], [('std::done', [])]),
        # guesses, replaced by declarations of the program
        Data('option', [('a', False)], [('none', []), ('some', [A])], True),
        Data('maybe', [('a', False)], [('nothing', []), ('just', [A])], True),
        Data('bool', [], [('true', []), ('false', [])], True),
        Data('unit', [], [('unit', [])], True),
    ]


RESERVED = ('int', 'rat', 'ord', 'set', 'string', 'str', 'std')

# name -> (sure of it, [(mode, type)]); a and b stand for name-free types
BUILTINS = {}


def _b(names, modes, *types, sure=False):
    for n in names.split():
        BUILTINS[n] = (sure, list(zip(modes, types)))


_b('member', '-+', A, SET_A, sure=True)
_b('int::add int::sub int::mul', '++-', INT, INT, INT, sure=True)
_b('int::div int::mod int::quot int::rem int::min int::max', '++-',
   INT, INT, INT)
_b('int::neg int::abs', '+-', INT, INT)
_b('rat::add rat::sub rat::mul rat::div rat::min rat::max', '++-',
   RAT, RAT, RAT)
_b('rat::neg rat::abs rat::inv', '+-', RAT, RAT)
_b('rat::of_int rat::from_int int::to_rat', '+-', INT, RAT)
_b('rat::floor rat::ceil rat::round rat::num rat::den rat::to_int', '+-',
   RAT, INT)
_b('ord::lt ord::le ord::gt ord::ge ord::eq ord::ne', '++', A, A, sure=True)
_b('ord::min ord::max', '++-', A, A, A)
_b('set::card', '+-', SET_A, INT, sure=True)
_b('set::insert', '++-', A, SET_A, SET_A, sure=True)
_b('set::remove set::delete', '++-', A, SET_A, SET_A)
_b('set::union set::inter set::intersect set::intersection set::diff '
   'set::difference set::minus', '++-', SET_A, SET_A, SET_A)
_b('set::subset', '++', SET_A, SET_A)
_b('set::member', '-+', A, SET_A)
_b('set::to_list', '+-', SET_A, LIST_A)
_b('set::from_list set::of_list', '+-', LIST_A, SET_A)
_b('string::concat string::append str::concat str::append', '++-',
   STR, STR, STR)
_b('string::length string::len str::length str::len', '+-', STR, INT)


def reserved(name):
    return '::' in name and name.split('::', 1)[0] in RESERVED


# ---------------------------------------------------------------- terms

def term_vars(t, out=None):
    """All variables of a term (also of a malformed one)."""
    if out is None:
        out = set()
    stack = [t]
    while stack:
        t = stack.pop()
        if isinstance(t, list):
            stack.extend(t)
        elif isinstance(t, dict):
            if t.get('term') == 'var':
                out.add(t.get('name'))
            else:
                for k, v in t.items():
                    if k != 'as' and isinstance(v, (dict, list)):
                        stack.append(v)
    return out


def strip(t):
    while isinstance(t, dict) and t.get('term') == 'ascription':
        t = t['of']
    return t


class Ground:
    """Which variables are complete, with the equations still open (A7)."""

    def __init__(self, g=(), eqs=()):
        self.g = set(g)
        self.eqs = list(eqs)

    def copy(self):
        return Ground(self.g, self.eqs)

    def has(self, t):
        return term_vars(t) <= self.g

    def add(self, vs):
        vs = set(vs) - self.g
        if not vs:
            return
        self.g |= vs
        self.close()

    def close(self):
        changed = True
        while changed and self.eqs:
            changed = False
            rest = []
            for l, r in self.eqs:
                if l <= self.g or r <= self.g:
                    if not (l <= self.g and r <= self.g):
                        self.g |= l | r
                        changed = True
                else:
                    rest.append((l, r))
            self.eqs = rest

    def equate(self, l, r):
        l, r = strip(l), strip(r)
        if l.get('term') == 'con' == r.get('term') and \
                l['name'] == r['name'] and len(l['args']) == len(r['args']):
            for x, y in zip(l['args'], r['args']):
                self.equate(x, y)
            return
        self.eqs.append((term_vars(l), term_vars(r)))
        self.close()

    def sets_complete(self, t, where):
        """The elements of a written set must be complete (A8)."""
        stack = [t]
        while stack:
            t = stack.pop()
            if not isinstance(t, dict):
                continue
            if t.get('term') == 'set' and not self.has(t):
                fail('unbound variable within a set in ' + where)
            stack.extend(t.get('args') or [])
            stack.extend(t.get('elements') or [])
            if t.get('term') == 'ascription':
                stack.append(t['of'])


# ---------------------------------------------------------------- program

class Sig:
    def __init__(self, kind, name, params, flags):
        self.kind = kind          # 'predicate', 'table', 'procedure'
        self.name = name
        self.params = params      # list of (mode, type), mode '!' for prom
        self.flags = flags        # type parameter -> name-free?


class Scope:
    """What is visible at a place of a body."""

    def __init__(self, flags, names, owner=None):
        self.flags = flags        # type parameters
        self.vars = {}
        self.names = dict(names)  # channels and futures -> type
        self.caps = {}            # write rights still to be used -> type
        self.capinfo = {}         # every right that ever was visible
        self.ground = Ground()
        self.owner = owner

    def copy(self):
        s = Scope(self.flags, self.names, self.owner)
        s.vars = dict(self.vars)
        s.caps = dict(self.caps)
        s.capinfo = dict(self.capinfo)
        s.ground = self.ground.copy()
        return s


class Checker:
    def __init__(self, prog):
        self.prog = prog
        self.data = {}
        self.cons = {}
        self.preds = {}
        self.procs = {}
        self.ext = {}
        self.clauses = {}         # predicate -> list of (params, goals)
        self.edges = []           # instantiations of type parameters
        self.tabled = []          # predicates asked by tabled and bulk queries
        self.tvs = []
        self.nf_needed = []

    # ------------------------------------------------ types

    def read(self, j):
        k = j['type']
        if k in ('int', 'rat', 'string'):
            return (k,)
        if k == 'data':
            return ('data', j['name'], tuple(map(self.read, j.get('args') or [])))
        if k == 'param':
            return ('param', j['name'])
        if k in ('ch', 'snd', 'rcv'):
            return (k, self.read(j['payload']),
                    tuple(map(self.read, j.get('promises') or [])))
        if k in ('fut', 'set'):
            return (k, self.read(j['of']))
        fail('unknown type %s' % k)

    def params_of(self, j, out):
        """Type parameters in a JSON type with their name-free signs."""
        if isinstance(j, dict):
            if j.get('type') == 'param':
                out[j['name']] = out.get(j['name'], False) or \
                    bool(j.get('name_free'))
            for v in j.values():
                self.params_of(v, out)
        elif isinstance(j, list):
            for v in j:
                self.params_of(v, out)
        return out

    def name_free(self, t, flags):
        t = find(t)
        if isinstance(t, TV):
            return True
        k = t[0]
        if k in ('ch', 'snd', 'rcv', 'fut'):
            return False
        if k == 'param':
            return bool(flags.get(t[1]))
        if k == 'data':
            return t[1] in self.clean and \
                all(self.name_free(x, flags) for x in t[2])
        return True

    def compute_clean(self):
        """Data types whose own constructors carry no names (greatest fixpoint)."""
        everything = _AllTrue()
        self.clean = set(self.data)
        changed = True
        while changed:
            changed = False
            for d in self.data.values():
                if d.name in self.clean and not all(
                        self.name_free(t, everything)
                        for _, args in d.alts for t in args):
                    self.clean.discard(d.name)
                    changed = True

    def well_formed(self, t, flags, where):
        k = t[0]
        if k == 'param':
            if t[1] not in flags:
                fail('type parameter %s is not declared in %s' % (t[1], where))
        elif k == 'data':
            d = self.data.get(t[1])
            if d is None:
                fail('unknown type %s in %s' % (t[1], where))
            if len(d.params) != len(t[2]):
                fail('type %s with a wrong number of arguments in %s'
                     % (t[1], where))
            for (_, nf), x in zip(d.params, t[2]):
                self.well_formed(x, flags, where)
                if nf and not self.name_free(x, flags):
                    fail('%s needs a name-free argument, not %s, in %s'
                         % (t[1], show(x), where))
            return
        for x in parts(t):
            self.well_formed(x, flags, where)
        if k == 'set' and not self.name_free(t[1], flags):
            fail('set of %s, which is not name-free, in %s' % (show(t[1]), where))

    def typ(self, j, flags, where):
        t = self.read(j)
        self.well_formed(t, flags, where)
        return t

    # ------------------------------------------------ inference

    def fresh(self, kind=None):
        v = TV(kind)
        self.tvs.append(v)
        return v

    def settle(self, flags, where):
        """Ends the inference of one action or goal."""
        tvs, self.tvs = self.tvs, []
        needed, self.nf_needed = self.nf_needed, []
        for v in tvs:
            if v.ref is None:
                if v.kind == 'num':
                    v.ref = INT
                elif v.kind is None:
                    fail('type not determined in ' + where)
        for t, why in needed:
            if not self.name_free(t, flags):
                fail('%s needs a name-free type, not %s, in %s'
                     % (why, show(t), where))

    def infer(self, t, sc, where):
        if not isinstance(t, dict) or 'term' not in t:
            if isinstance(t, dict) and 'capability' in t:
                fail('a promise where a value is expected in ' + where)
            fail('not a term in ' + where)
        k = t['term']
        if k == 'var':
            if t['name'] not in sc.vars:
                if ('variable', t['name']) in sc.capinfo:
                    fail('promise %s used as a value in %s' % (t['name'], where))
                fail('unknown variable %s in %s' % (t['name'], where))
            return sc.vars[t['name']]
        if k == 'int':
            if not re.fullmatch(r'[+-]?\d+', str(t['value'])):
                fail('not an integer in ' + where)
            return self.fresh('num')
        if k == 'rat':
            v = str(t['value'])
            if '/' in v and int(v.split('/')[1]) == 0:
                fail('denominator zero in ' + where)
            return RAT
        if k == 'string':
            return STR
        if k == 'name':
            if t['name'] not in sc.names:
                fail('unknown name %s in %s' % (t['name'], where))
            return sc.names[t['name']]
        if k == 'end':
            c = find(sc.names.get(t['name']) or sc.vars.get(t['name'])
                     or fail('unknown channel %s in %s' % (t['name'], where)))
            if c[0] != 'ch':
                fail('end of something that is no channel in ' + where)
            if t['pole'] not in ('send', 'receive'):
                fail('unknown end in ' + where)
            return ('snd' if t['pole'] == 'send' else 'rcv', c[1], c[2])
        if k == 'set':
            e = self.fresh()
            self.nf_needed.append((e, 'a set'))
            for x in t['elements']:
                unify(self.infer(x, sc, where), e, where)
            return ('set', e)
        if k == 'tuple':
            xs = t.get('elements', t.get('args', t.get('of', [])))
            ts = [self.infer(x, sc, where) for x in xs]
            if len(ts) == 1:
                return ts[0]
            if len(ts) == 2:
                return ('data', 'pair', tuple(ts))
            return self.fresh('wild')
        if k == 'ascription':
            a = self.typ(t['as'], sc.flags, where)
            unify(self.infer(t['of'], sc, where), a, where)
            return a
        if k == 'con':
            args = t.get('args') or []
            if t['name'] not in self.cons:
                if t['name'].startswith('std::'):
                    for x in args:
                        self.infer(x, sc, where)
                    return ('data', 'std::outcome', ())
                fail('unknown constructor %s in %s' % (t['name'], where))
            d, types = self.cons[t['name']]
            if len(types) != len(args):
                fail('constructor %s with a wrong number of arguments in %s'
                     % (t['name'], where))
            m = {}
            for p, nf in d.params:
                m[p] = self.fresh()
                if nf:
                    self.nf_needed.append((m[p], d.name))
            for x, ty in zip(args, types):
                unify(self.infer(x, sc, where), subst(ty, m), where)
            return ('data', d.name, tuple(m[p] for p, _ in d.params))
        fail('unknown term %s in %s' % (k, where))

    # ------------------------------------------------ calls

    def signature(self, query, where):
        """-> list of (mode, type with fresh variables), the map, the Sig"""
        name = query['predicate']
        args = query.get('args') or []
        if name in self.preds:
            s = self.preds[name]
            m = self.instance(s)
            ps = [(mo, subst(t, m)) for mo, t in s.params]
        else:
            s, m = None, {}
            known = BUILTINS.get(name)
            if known and (known[0] or len(known[1]) == len(args)):
                e = self.fresh()
                m = {'a': e}
                ps = [(mo, subst(t, m)) for mo, t in known[1]]
                if any(x is e or (isinstance(x, tuple) and e in parts(x))
                       for _, x in ps):
                    self.nf_needed.append((e, name))
                else:
                    self.tvs.remove(e)
                m = {}
            elif reserved(name):
                ps = [('?', self.fresh('wild')) for _ in args]
            elif name in self.procs:
                fail('procedure %s asked as a predicate in %s' % (name, where))
            else:
                fail('unknown predicate %s in %s' % (name, where))
        if len(ps) != len(args):
            fail('%s with a wrong number of arguments in %s' % (name, where))
        return ps, m, s

    def instance(self, sig):
        m = {}
        for p, nf in sig.flags.items():
            m[p] = self.fresh()
            if nf:
                self.nf_needed.append((m[p], sig.name))
        return m

    def type_query(self, query, sc, where):
        """Types the arguments; returns (modes, continuation after settle)."""
        ps, m, s = self.signature(query, where)
        args = query.get('args') or []
        for (_, t), a in zip(ps, args):
            unify(self.infer(a, sc, where), t, where + ', ' + query['predicate'])
        if s is not None and m:
            self.note_instance(sc.owner, s.kind, s.name, m)
        return ps

    def note_instance(self, owner, kind, name, m):
        if owner is not None:
            self.edges.append((owner, (kind, name), m))

    def query_modes(self, ps, args, gr, where, name):
        """Inputs must be complete; returns the variables that are answered."""
        out = set()
        for (mo, _), a in zip(ps, args):
            if mo == '+':
                if not gr.has(a):
                    fail('input of %s is not complete in %s' % (name, where))
            else:
                gr.sets_complete(a, where)
                out |= term_vars(a)
        if ps and all(mo == '?' for mo, _ in ps) and len(ps) > 1 and \
                not any(gr.has(a) for a in args):
            fail('input of %s is not complete in %s' % (name, where))
        return out

    # ------------------------------------------------ declarations

    def run(self):
        p = self.prog
        if not isinstance(p, dict) or 'main' not in p:
            fail('not a program')
        self.declare_data(p.get('data') or [])
        for e in p.get('ext') or []:
            if e['name'] in self.ext:
                fail('external channel %s declared twice' % e['name'])
            t = self.typ(e['type'], {}, 'ext ' + e['name'])
            ps = tuple(self.typ(x, {}, 'ext ' + e['name'])
                       for x in e.get('promises') or [])
            self.ext[e['name']] = ('ch', t, ps)
        for d in p.get('predicates') or []:
            self.declare(d, 'predicate')
        for d in p.get('tables') or []:
            self.declare(d, 'table')
        for d in p.get('procedures') or []:
            self.declare(d, 'procedure')
        for d in p.get('tables') or []:
            self.table(d)
        for d in p.get('predicates') or []:
            self.predicate(d)
        for d in p.get('procedures') or []:
            self.procedure(d)
        sc = Scope({}, self.ext)
        rest = self.process(p['main'], sc, 'main')[1]
        if rest:
            fail('promise %s is not used in main' % sorted(rest)[0][1])
        self.regular()
        self.stratified()
        for name, where in self.tabled:
            self.eligible(name, where)

    def declare_data(self, decls):
        for d in prelude():
            self.data[d.name] = d
            for c, ts in d.alts:
                self.cons[c] = (d, ts)
        mine = []
        for j in decls:
            name = j['name']
            if reserved(name):
                fail('type name %s is reserved' % name)
            if name in ('int', 'rat', 'string') or \
                    (name in self.data and not self.data[name].soft):
                fail('type %s declared twice' % name)
            if name in self.data:
                for c, _ in self.data[name].alts:
                    if self.cons[c][0] is self.data[name]:
                        del self.cons[c]
            ps = [(x['name'], bool(x.get('name_free')))
                  for x in j.get('parameters') or []]
            if len({x for x, _ in ps}) != len(ps):
                fail('type %s with a repeated parameter' % name)
            d = Data(name, ps, [])
            self.data[name] = d
            mine.append((d, j))
        for d, j in mine:
            for a in j.get('alternatives') or []:
                c = a['constructor']
                if reserved(c):
                    fail('constructor name %s is reserved' % c)
                if c in self.cons and not self.cons[c][0].soft:
                    fail('constructor %s declared twice' % c)
                ts = [self.read(x) for x in a.get('args') or []]
                d.alts.append((c, ts))
                self.cons[c] = (d, ts)
        self.compute_clean()
        for d, _ in mine:
            flags = dict(d.params)
            for c, ts in d.alts:
                for t in ts:
                    self.well_formed(t, flags, 'data ' + d.name)
        for d in self.data.values():
            for c, ts in d.alts:
                for t in ts:
                    self.data_edges(d, t)

    def data_edges(self, d, t):
        if t[0] == 'data':
            e = self.data[t[1]]
            self.edges.append((('data', d.name), ('data', e.name),
                               {p: x for (p, _), x in zip(e.params, t[2])}))
        for x in parts(t):
            self.data_edges(d, x)

    def declare(self, j, kind):
        name = j['name']
        if name in BUILTINS or reserved(name):
            fail('%s is the name of a built-in predicate' % name)
        if name in self.preds or name in self.procs:
            fail('%s declared twice' % name)
        where = kind + ' ' + name
        flags = self.params_of(j['signature'], {})
        if kind == 'table' and flags:
            fail('type parameter in ' + where)
        params = []
        for x in j['signature']:
            if 'promise' in x:
                if kind != 'procedure':
                    fail('promise in the signature of ' + where)
                params.append(('!', self.typ(x['promise'], flags, where)))
            else:
                if x['mode'] not in ('+', '-'):
                    fail('unknown mode in ' + where)
                t = self.typ(x['type'], flags, where)
                if kind == 'table' and not self.name_free(t, flags):
                    fail('%s has a column that is not name-free' % where)
                params.append((x['mode'], t))
        target = self.procs if kind == 'procedure' else self.preds
        target[name] = Sig(kind, name, params, flags)

    def table(self, j):
        s = self.preds[j['name']]
        where = 'table ' + s.name
        for row in j.get('rows') or []:
            if len(row) != len(s.params):
                fail('row of a wrong length in ' + where)
            sc = Scope({}, {})
            for x, (_, t) in zip(row, s.params):
                if term_vars(x):
                    fail('variable in a row of ' + where)
                unify(self.infer(x, sc, where), t, where)
                self.settle({}, where)

    def head(self, c, s, where):
        ps = c['parameters']
        if len(ps) != len(s.params):
            fail('clause with a wrong number of parameters in ' + where)
        if len(set(ps)) != len(ps):
            fail('repeated parameter in ' + where)
        return ps

    # ------------------------------------------------ predicates

    def predicate(self, j):
        s = self.preds[j['name']]
        where = 'predicate ' + s.name
        self.clauses[s.name] = []
        for c in j.get('clauses') or []:
            ps = self.head(c, s, where)
            sc = Scope(s.flags, self.ext, ('predicate', s.name))
            for x, (mo, t) in zip(ps, s.params):
                sc.vars[x] = t
            goals = c.get('body') or []
            if not isinstance(goals, list):
                fail('body of ' + where + ' is no list of goals')
            self.type_goals(goals, sc, where)
            g = Ground([x for x, (mo, _) in zip(ps, s.params) if mo == '+'])
            self.mode_goals(goals, g, where, self.pred_modes)
            for x, (mo, _) in zip(ps, s.params):
                if x not in g.g:
                    fail('output %s is not complete at the end of %s'
                         % (x, where))
            self.clauses[s.name].append((ps, goals))

    def type_goals(self, goals, sc, where):
        for i, g in enumerate(goals):
            k = g['goal']
            w = where
            if k == 'exists':
                sc.vars[g['variable']] = self.typ(g['type'], sc.flags, w)
            elif k == 'unify':
                unify(self.infer(g['left'], sc, w),
                      self.infer(g['right'], sc, w), w)
            elif k in ('call', 'not'):
                self.type_query(g['query'], sc, w)
            elif k == 'aggregate':
                inner = Scope(sc.flags, sc.names, sc.owner)
                inner.vars = dict(sc.vars)
                ts = []
                for v in g['tuple']:
                    t = self.typ(v['type'], sc.flags, w)
                    inner.vars[v['variable']] = t
                    ts.append(t)
                    if not self.name_free(t, sc.flags):
                        fail('aggregate over %s, which is not name-free, in %s'
                             % (show(t), w))
                if not ts:
                    fail('aggregate without a variable in ' + w)
                self.type_query(g['query'], inner, w)
                d = self.infer(g['destination'], sc, w)
                op = g['aggregate']
                if op == 'count':
                    unify(d, INT, w)
                elif op in ('sum', 'min', 'max'):
                    # the value is the first component; the last is let
                    # through as well (A12)
                    dd = find(d)
                    t = ts[0]
                    if dd != t and not isinstance(dd, TV) and dd == ts[-1]:
                        t = ts[-1]
                    if op == 'sum' and t not in (INT, RAT):
                        fail('sum over %s in %s' % (show(t), w))
                    unify(d, t, w)
                else:
                    fail('unknown aggregate %s' % op)
            else:
                fail('unknown goal %s in %s' % (k, w))
            self.settle(sc.flags, w)

    def pred_modes(self, query):
        """Modes of the arguments without touching the inference."""
        name = query['predicate']
        if name in self.preds:
            return self.preds[name].params
        known = BUILTINS.get(name)
        args = query.get('args') or []
        if known and len(known[1]) == len(args):
            return known[1]
        return [('?', None)] * len(args)

    def mode_goals(self, goals, gr, where, modes, recursive=None):
        """recursive: for eligibility, whether this clause calls its own
        component; then no new values may be built (A15)."""
        for g in goals:
            k = g['goal']
            if k == 'exists':
                gr.g.discard(g['variable'])
            elif k == 'unify':
                l, r = g['left'], g['right']
                gr.sets_complete(l, where)
                gr.sets_complete(r, where)
                if recursive:
                    for x, y in ((l, r), (r, l)):
                        if strip(x).get('term') in ('con', 'set', 'tuple') and \
                                term_vars(x) and not gr.has(y):
                            fail('builds values in recursion in ' + where)
                gr.equate(l, r)
            elif k == 'call':
                q = g['query']
                out = self.query_modes(modes(q), q.get('args') or [], gr,
                                       where, q['predicate'])
                gr.add(out)
            elif k == 'not':
                q = g['query']
                if not gr.has(q.get('args') or []):
                    fail('unbound variable under not in ' + where)
            elif k == 'aggregate':
                self.aggregate_modes(g, gr, where, modes)
                gr.sets_complete(g['destination'], where)
                gr.add(term_vars(g['destination']))

    def aggregate_modes(self, g, gr, where, modes):
        q = g['query']
        args = q.get('args') or []
        own = {v['variable'] for v in g['tuple']}
        if not term_vars(args) - own <= gr.g:
            fail('unbound variable within an aggregate in ' + where)
        inner = Ground(gr.g - own)
        out = self.query_modes(modes(q), args, inner, where, q['predicate'])
        if not own <= out | inner.g:
            fail('variable of an aggregate is not answered by its query in '
                 + where)

    # ------------------------------------------------ processes

    def procedure(self, j):
        s = self.procs[j['name']]
        where = 'procedure ' + s.name
        for c in j.get('clauses') or []:
            ps = self.head(c, s, where)
            sc = Scope(s.flags, self.ext, ('procedure', s.name))
            for x, (mo, t) in zip(ps, s.params):
                if mo == '!':
                    sc.caps[('variable', x)] = t
                    sc.capinfo[('variable', x)] = t
                else:
                    sc.vars[x] = t
                    if mo == '+':
                        sc.ground.g.add(x)
            g, rest = self.process(c['body'], sc, where)
            if rest:
                fail('promise %s is not used in %s' % (sorted(rest)[0][1], where))
            for x, (mo, _) in zip(ps, s.params):
                if mo == '-' and x not in g:
                    fail('output %s is not complete at the end of %s'
                         % (x, where))

    def use(self, cap, sc, where):
        """A write right is used: it must be there, and is gone afterwards."""
        if not isinstance(cap, dict) or 'capability' not in cap:
            fail('a value where a promise is expected in ' + where)
        key = (cap['capability'], cap['name'])
        if key not in sc.capinfo:
            fail('%s is not a promise in %s' % (cap['name'], where))
        if key not in sc.caps:
            fail('promise %s is used twice in %s' % (cap['name'], where))
        return sc.caps.pop(key)

    def give(self, name, kind, t, sc):
        sc.caps[(kind, name)] = t
        sc.capinfo[(kind, name)] = t

    def channel(self, term, sc, where, ends, what):
        t = find(self.infer(term, sc, where))
        if isinstance(t, TV) or t[0] not in ends:
            fail('%s on %s in %s' % (what, show(t), where))
        if not sc.ground.has(term):
            fail('%s on an unbound variable in %s' % (what, where))
        return t

    def complete(self, t, sc, where, what):
        if not sc.ground.has(t):
            fail('%s is not complete in %s' % (what, where))

    def received(self, j, t, sc, where):
        names = j.get('promises') or []
        if len(names) != len(t[2]):
            fail('message with a wrong number of promises in ' + where)
        sc.vars[j['variable']] = t[1]
        sc.ground.add([j['variable']])
        for u, pt in zip(names, t[2]):
            self.give(u, 'variable', pt, sc)

    def process(self, p, sc, where):
        """-> (complete variables at the end, rights not used)"""
        while True:
            k = p['process']
            if k == '0':
                return sc.ground.g, set(sc.caps)
            if k == 'act':
                self.action(p['act'], sc, where)
                p = p['then']
            elif k == 'exists':
                sc.vars[p['variable']] = self.typ(p['type'], sc.flags, where)
                sc.ground.g.discard(p['variable'])
                p = p['in']
            elif k == 'new future':
                t = self.typ(p['type'], sc.flags, where)
                sc.names[p['name']] = ('fut', t)
                self.give(p['name'], 'future', t, sc)
                p = p['in']
            elif k == 'new channel':
                t = self.typ(p['payload'], sc.flags, where)
                ps = tuple(self.typ(x, sc.flags, where)
                           for x in p.get('promises') or [])
                if int(p.get('capacity', 1)) < 1:
                    fail('channel without capacity in ' + where)
                sc.names[p['name']] = ('ch', t, ps)
                p = p['in']
            elif k == 'if':
                q = p['query']
                ps = self.type_query(q, sc, where)
                self.settle(sc.flags, where)
                out = self.query_modes(ps, q.get('args') or [], sc.ground,
                                       where, q['predicate'])
                a = sc.copy()
                a.ground.add(out)
                return self.both(self.process(p['then'], a, where),
                                 self.process(p['else'], sc, where), where)
            elif k == 'on':
                t = self.channel(p['channel'], sc, where, ('ch', 'rcv'),
                                 'receive')
                self.settle(sc.flags, where)
                a = sc.copy()
                self.received(p, t, a, where)
                return self.both(self.process(p['then'], a, where),
                                 self.process(p['else'], sc, where), where)
            elif k == 'par':
                open_ = set(sc.vars) - sc.ground.g
                if open_:
                    shared = open_ & term_vars(p['left']) & term_vars(p['right'])
                    if shared:
                        fail('unbound variable %s shared by parallel '
                             'processes in %s' % (sorted(shared)[0], where))
                a = sc.copy()
                g1, rest = self.process(p['left'], a, where)
                mine = set(sc.caps)
                if rest - mine:
                    fail('promise %s is not used in %s'
                         % (sorted(rest - mine)[0][1], where))
                sc.caps = {c: t for c, t in sc.caps.items() if c in rest}
                g2, rest = self.process(p['right'], sc, where)
                return g1 | g2, rest
            else:
                fail('unknown process %s in %s' % (k, where))

    def both(self, a, b, where):
        if a[1] != b[1]:
            fail('promise %s is not used in every branch of %s'
                 % (sorted(a[1] ^ b[1])[0][1], where))
        return a[0] & b[0], a[1]

    def action(self, a, sc, where):
        k = a['action']
        if k == 'send':
            t = self.channel(a['channel'], sc, where, ('ch', 'snd'), 'send')
            unify(self.infer(a['value'], sc, where), t[1], where + ', send')
            self.settle(sc.flags, where)
            self.complete(a['value'], sc, where, 'message')
            caps = a.get('capabilities') or []
            if len(caps) != len(t[2]):
                fail('message with a wrong number of promises in ' + where)
            for c, pt in zip(caps, t[2]):
                unify(self.use(c, sc, where), pt, where + ', send')
        elif k == 'receive':
            t = self.channel(a['channel'], sc, where, ('ch', 'rcv'), 'receive')
            self.settle(sc.flags, where)
            self.received(a, t, sc, where)
        elif k == 'unify':
            unify(self.infer(a['left'], sc, where),
                  self.infer(a['right'], sc, where), where)
            self.settle(sc.flags, where)
            sc.ground.sets_complete(a['left'], where)
            sc.ground.sets_complete(a['right'], where)
            sc.ground.equate(a['left'], a['right'])
        elif k == 'resolve':
            t = self.use(a['promise'], sc, where)
            unify(self.infer(a['value'], sc, where), t, where + ', resolve')
            self.settle(sc.flags, where)
            self.complete(a['value'], sc, where, 'value of a promise')
        elif k == 'wait':
            t = self.channel(a['future'], sc, where, ('fut',), 'wait')
            self.settle(sc.flags, where)
            sc.vars[a['variable']] = t[1]
            sc.ground.add([a['variable']])
        elif k in ('call', 'spawn', 'group'):
            self.invoke(a, k, sc, where)
        elif k == 'once':
            q = a['query']
            ps = self.type_query(q, sc, where)
            self.settle(sc.flags, where)
            sc.ground.add(self.query_modes(ps, q.get('args') or [], sc.ground,
                                           where, q['predicate']))
        elif k == 'all':
            self.all(a, sc, where)
        else:
            fail('unknown action %s in %s' % (k, where))

    def invoke(self, a, k, sc, where):
        name = a['procedure']
        if name not in self.procs:
            fail('unknown procedure %s in %s' % (name, where))
        s = self.procs[name]
        args = a.get('args') or []
        if len(args) != len(s.params):
            fail('%s with a wrong number of arguments in %s' % (name, where))
        if k != 'call' and any(mo == '-' for mo, _ in s.params):
            fail('%s of %s, which has an output, in %s' % (k, name, where))
        m = self.instance(s)
        out = set()
        for (mo, t), x in zip(s.params, args):
            t = subst(t, m)
            if mo == '!':
                unify(self.use(x, sc, where), t, where + ', ' + name)
                continue
            unify(self.infer(x, sc, where), t, where + ', ' + name)
            if mo == '+':
                self.complete(x, sc, where, 'input of ' + name)
            else:
                sc.ground.sets_complete(x, where)
                out |= term_vars(x)
        if k == 'group':
            t = self.use(a['outcome'], sc, where)
            unify(t, ('data', 'std::outcome', ()), where + ', group')
        self.settle(sc.flags, where)
        if m:
            self.note_instance(sc.owner, 'procedure', name, m)
        sc.ground.add(out)

    def all(self, a, sc, where):
        q = a['query']
        args = q.get('args') or []
        ps = self.type_query(q, sc, where)
        e = self.infer(a['template'], sc, where)
        self.nf_needed.append((e, 'a set of answers'))
        unify(self.infer(a['destination'], sc, where), ('set', e),
              where + ', all')
        form = a['form']
        if form in ('tabled all', '@gpu all'):
            for _, t in ps:
                self.nf_needed.append((t, form))
        elif form != 'all':
            fail('unknown form %s' % form)
        self.settle(sc.flags, where)
        inner = sc.ground.copy()
        inner.add(self.query_modes(ps, args, sc.ground, where, q['predicate']))
        if not inner.has(a['template']):
            fail('template has a variable that the query does not answer in '
                 + where)
        sc.ground.sets_complete(a['destination'], where)
        sc.ground.add(term_vars(a['destination']))
        if form != 'all':
            self.tabled.append((q['predicate'], form + ' in ' + where))

    # ------------------------------------------------ whole program

    def regular(self):
        """No type parameter may grow around a cycle of instantiations (A5)."""
        graph, growing = {}, []
        for owner, callee, m in self.edges:
            for p, t in m.items():
                t = find(t)
                if isinstance(t, TV):
                    continue
                for x, inside in self.params_in(t, False):
                    u, v = (owner, x), (callee, p)
                    graph.setdefault(u, set()).add(v)
                    graph.setdefault(v, set())
                    if inside:
                        growing.append((u, v))
        comp = components(graph)
        for u, v in growing:
            if comp[u] == comp[v]:
                fail('recursion at ever larger types in %s %s' % u[0])

    def params_in(self, t, inside):
        t = find(t)
        if isinstance(t, TV):
            return
        if t[0] == 'param':
            yield t[1], inside
        for x in parts(t):
            yield from self.params_in(x, True)

    def stratified(self):
        graph, negative = {}, []
        for p, cs in self.clauses.items():
            graph.setdefault(p, set())
            for _, goals in cs:
                for g in goals:
                    q = g.get('query')
                    if q and q['predicate'] in self.clauses:
                        graph[p].add(q['predicate'])
                        graph.setdefault(q['predicate'], set())
                        if g['goal'] != 'call':
                            negative.append((p, q['predicate'], g['goal']))
        self.graph = graph
        self.comp = comp = components(graph)
        for p, q, k in negative:
            if comp[p] == comp[q]:
                fail('recursion of %s through %s' % (
                    p, 'negation' if k == 'not' else 'an aggregate'))

    def eligible(self, name, where):
        """Can the predicate be computed as a whole relation? (A14, A15)"""
        seen, todo = set(), [name]
        while todo:
            p = todo.pop()
            if p in seen:
                continue
            seen.add(p)
            self.eligible_builtin(p, where, False)
            if p not in self.clauses:
                continue
            s = self.preds[p]
            free = _AllTrue()
            for _, t in s.params:
                if not self.name_free(t, free):
                    fail('%s has a parameter that is not name-free, for %s'
                         % (p, where))
            for ps, goals in self.clauses[p]:
                rec = any(g.get('query') and
                          self.comp.get(g['query']['predicate'], -1)
                          == self.comp[p] for g in goals)
                for g in goals:
                    if g.get('query'):
                        q = g['query']['predicate']
                        self.eligible_builtin(q, where, rec)
                        todo.append(q)
                gr = Ground([x for x, (mo, t) in zip(ps, s.params)
                             if mo == '+' and t[0] == 'set'])
                try:
                    self.mode_goals(goals, gr, 'predicate ' + p,
                                    self.relation_modes, rec)
                    if not set(ps) <= gr.g:
                        fail('parameter not bound by the body of predicate '
                             + p)
                except Reject as e:
                    fail('%s is no relation for %s: %s' % (p, where, e))

    def relation_modes(self, query):
        ps = self.pred_modes(query)
        if query['predicate'] in self.preds:
            return [('+' if mo == '+' and t[0] == 'set' else '-', t)
                    for mo, t in ps]
        return ps

    def eligible_builtin(self, q, where, rec):
        if q in self.preds or q == 'member' or q == 'set::member':
            return
        prefix = q.split('::')[0]
        if prefix == 'ord':
            return
        if prefix in ('int', 'rat'):
            if rec:
                fail('%s in recursion for %s' % (q, where))
            return
        fail('%s is not suited to %s' % (q, where))


class _AllTrue(dict):
    def get(self, k, d=None):
        return True


def components(graph):
    """Strongly connected components (Tarjan, without recursion)."""
    index, low, comp, stack, on = {}, {}, {}, [], set()
    n = 0
    for root in graph:
        if root in index:
            continue
        work = [(root, iter(graph[root]))]
        index[root] = low[root] = len(index)
        stack.append(root)
        on.add(root)
        while work:
            v, it = work[-1]
            for w in it:
                if w not in index:
                    index[w] = low[w] = len(index)
                    stack.append(w)
                    on.add(w)
                    work.append((w, iter(graph[w])))
                    break
                if w in on:
                    low[v] = min(low[v], index[w])
            else:
                work.pop()
                if work:
                    u = work[-1][0]
                    low[u] = min(low[u], low[v])
                if low[v] == index[v]:
                    while True:
                        w = stack.pop()
                        on.discard(w)
                        comp[w] = n
                        if w == v:
                            break
                    n += 1
    return comp


# ---------------------------------------------------------------- main

def verdict(prog):
    """-> None for accept, else the reason"""
    try:
        Checker(prog).run()
        return None
    except Reject as e:
        return str(e) or 'rejected'
    except RecursionError:
        return 'nested too deeply'
    except Exception as e:          # a program that makes no sense
        return 'malformed program (%s: %s)' % (type(e).__name__, e)


def check_file(path):
    try:
        with open(path, encoding='utf-8') as f:
            prog = json.load(f)
    except RecursionError:
        return 'nested too deeply'
    except Exception as e:
        return 'not readable (%s)' % type(e).__name__
    return verdict(prog)


def main():
    for path in sys.argv[1:]:
        why = check_file(path)
        name = os.path.splitext(os.path.basename(path))[0]
        if why is None:
            line = '%s\taccept\t' % name
        else:
            line = '%s\treject\t%s' % (name, ' '.join(why.split()))
        sys.stdout.buffer.write((line + '\n').encode('utf-8', 'replace'))
    sys.stdout.buffer.flush()


if __name__ == '__main__':
    sys.setrecursionlimit(200000)
    threading.stack_size(512 * 1024 * 1024)
    t = threading.Thread(target=main)
    t.start()
    t.join()
