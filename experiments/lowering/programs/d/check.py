#!/usr/bin/env python3
"""Decides whether a StreamLog program in the neutral form is accepted or rejected.

python3 check.py FILE...   prints   name <TAB> accept|reject <TAB> reason

The rules are assumptions; NOTES.md lists them with their alternatives.
"""
import json
import os
import re
import sys
import threading


class Reject(Exception):
    pass


def need(cond, why):
    if not cond:
        raise Reject(why)


# ------------------------------------------------------------------ types
# ('int',) ('rat',) ('string',) ('any',) ('data', n, args) ('param', n, nf)
# ('ch'|'snd'|'rcv', payload, promises) ('fut', t) ('set', t) ('tv', k)

INT, RAT, STRING, ANY = ('int',), ('rat',), ('string',), ('any',)
CHANNELS = ('ch', 'snd', 'rcv')
NF = ('param', '$a', True)          # the name-free parameter of built-ins
OUTCOME = ('data', 'std::outcome', ())


def set_of(t):
    return ('set', t)


def show(t):
    k = t[0]
    if k == 'data':
        return t[1] + ('(' + ', '.join(map(show, t[2])) + ')' if t[2] else '')
    if k == 'param':
        return t[1]
    if k in CHANNELS:
        s = show(t[1])
        if t[2]:
            s += '; ' + ', '.join('prom ' + show(p) for p in t[2])
        return k + '(' + s + ')'
    if k in ('fut', 'set'):
        return k + '(' + show(t[1]) + ')'
    if k == 'tv':
        return '?'
    return k


def read_type(j):
    need(isinstance(j, dict) and 'type' in j,
         'a promise type stands where a value type is needed'
         if isinstance(j, dict) and 'promise' in j else 'malformed type')
    k = j['type']
    if k in ('int', 'rat', 'string'):
        return (k,)
    if k == 'data':
        return ('data', j['name'], tuple(read_type(a) for a in j.get('args') or []))
    if k == 'param':
        return ('param', j['name'], bool(j.get('name_free')))
    if k in CHANNELS:
        proms = []
        for p in j.get('promises') or []:
            proms.append(read_type(p['promise'] if 'promise' in p else p))
        return (k, read_type(j['payload']), tuple(proms))
    if k in ('fut', 'set'):
        return (k, read_type(j['of']))
    raise Reject('unknown type ' + str(k))


def children(t):
    k = t[0]
    if k == 'data':
        return t[2]
    if k in CHANNELS:
        return (t[1],) + t[2]
    if k in ('fut', 'set'):
        return (t[1],)
    return ()


def params_of(t, out=None):
    out = [] if out is None else out
    if t[0] == 'param' and t not in out:
        out.append(t)
    for c in children(t):
        params_of(c, out)
    return out


def subst(t, m):
    k = t[0]
    if k == 'param':
        return m.get(t, t)
    if k == 'data':
        return ('data', t[1], tuple(subst(a, m) for a in t[2]))
    if k in CHANNELS:
        return (k, subst(t[1], m), tuple(subst(a, m) for a in t[2]))
    if k in ('fut', 'set'):
        return (k, subst(t[1], m))
    return t


# --------------------------------------------------------------- built-ins
# name -> (modes, types, kind); kind 'test' makes no new value, 'make' does

def _builtins():
    b = {}

    def add(names, modes, types, kind='make'):
        for n in names.split():
            b[n] = (modes, types, kind)

    add('ord::lt ord::le ord::gt ord::ge ord::eq ord::ne ord::neq ord::leq ord::geq',
        '++', (NF, NF), 'test')
    add('ord::min ord::max', '++-', (NF, NF, NF), 'test')
    for ns, t in (('int', INT), ('rat', RAT)):
        add(' '.join(ns + '::' + o for o in ('add', 'sub', 'mul', 'div', 'min', 'max')),
            '++-', (t, t, t))
        add(' '.join(ns + '::' + o for o in ('neg', 'abs')), '+-', (t, t))
    add('int::mod int::rem int::quot int::pow int::gcd', '++-', (INT, INT, INT))
    add('int::sign', '+-', (INT, INT))
    add('rat::floor rat::ceil rat::round rat::num rat::den rat::sign', '+-', (RAT, INT))
    add('rat::of_int rat::from_int int::to_rat', '+-', (INT, RAT))
    add('string::concat string::append', '++-', (STRING,) * 3)
    add('string::length string::len', '+-', (STRING, INT))
    s = set_of(NF)
    add('set::card set::size', '+-', (s, INT))
    add('set::insert set::remove set::delete', '++-', (NF, s, s))
    add('set::union set::inter set::intersect set::intersection set::diff set::difference',
        '++-', (s, s, s))
    add('set::subset', '++', (s, s), 'test')
    add('member', '-+', (NF, s), 'relation')
    return b


BUILTINS = _builtins()
RESERVED = ('int', 'rat', 'string', 'set', 'ord', 'std')


def namespace(name):
    return name.split('::')[0] if '::' in name else None


# ------------------------------------------------------------ declarations

class Decl:
    """A predicate, table, procedure or built-in."""

    def __init__(self, name, kind, modes, types, clauses=()):
        self.name, self.kind, self.modes, self.types = name, kind, modes, types
        self.clauses = clauses
        self.params = []
        for t in types:
            params_of(t, self.params)


class Checker:
    def __init__(self, j):
        need(isinstance(j, dict), 'malformed program')
        self.j = j
        self.data = {}          # name -> (params, [(constructor, arg types)])
        self.cons = {}          # constructor -> (data name, arg types)
        self.queries = {}       # predicates, tables, built-ins
        self.procs = {}
        self.ext = {}
        self.data_nf = {}
        self.fresh = 0
        self.instances = []     # (caller, callee, {param: type}) for the growth check
        self.edges = []         # (predicate, predicate, negative)
        self.bulk = []          # (predicate name, argument types, form)
        self.here = None        # name of the definition under check
        self.scope = ()         # type parameters in scope

    # -- types -----------------------------------------------------------

    def add_data(self, name, params, alts):
        need(name not in self.data, 'type %s is declared twice' % name)
        need(len(set(p[1] for p in params)) == len(params),
             'type %s has a parameter twice' % name)
        self.data[name] = (params, alts)
        for c, args in alts:
            need(c not in self.cons, 'constructor %s is declared twice' % c)
            self.cons[c] = (name, args)

    def name_free(self, t):
        k = t[0]
        if k in CHANNELS or k == 'fut':
            return False
        if k == 'param':
            return t[2]
        if k == 'set':
            return self.name_free(t[1])
        if k == 'data':
            return self.data_nf.get(t[1], True) and all(map(self.name_free, t[2]))
        return True

    def solve_data_nf(self):
        """Greatest fixpoint: no constructor holds a name when the parameters do not."""
        self.data_nf = {d: True for d in self.data}

        def nf(t):
            k = t[0]
            if k in CHANNELS or k == 'fut':
                return False
            if k == 'data':
                return self.data_nf.get(t[1], True) and all(map(nf, t[2]))
            return all(map(nf, children(t)))
        changed = True
        while changed:
            changed = False
            for d, (_, alts) in self.data.items():
                if self.data_nf[d] and not all(nf(a) for _, args in alts for a in args):
                    self.data_nf[d] = False
                    changed = True

    def well_formed(self, t, scope, where):
        """`scope` holds the permitted type parameters; None permits all."""
        k = t[0]
        if k == 'param':
            need(scope is None or t in scope,
                 'type parameter %s is not in scope in %s' % (t[1], where))
        elif k == 'data':
            need(t[1] in self.data, 'unknown type %s in %s' % (t[1], where))
            params = self.data[t[1]][0]
            need(len(params) == len(t[2]),
                 'type %s has a wrong number of arguments in %s' % (t[1], where))
        for c in children(t):
            self.well_formed(c, scope, where)
        if k == 'data':
            for p, a in zip(self.data[t[1]][0], t[2]):
                need(not p[2] or self.name_free(a),
                     '%s needs a name-free argument, not %s' % (t[1], show(a)))
        elif k == 'set':
            need(self.name_free(t[1]),
                 'set of %s, which is not name-free' % show(t[1]))

    # -- inference within one goal or action -------------------------------

    def begin(self):
        self.bind, self.numeric, self.nf_needs, self.pending = {}, set(), [], []
        self.tvs = []

    def tv(self, numeric=False):
        self.fresh += 1
        t = ('tv', self.fresh)
        self.tvs.append(t)
        if numeric:
            self.numeric.add(t)
        return t

    def walk(self, t):
        while t[0] == 'tv' and t in self.bind:
            t = self.bind[t]
        return t

    def resolve(self, t):
        t = self.walk(t)
        k = t[0]
        if k == 'data':
            return ('data', t[1], tuple(self.resolve(a) for a in t[2]))
        if k in CHANNELS:
            return (k, self.resolve(t[1]), tuple(self.resolve(a) for a in t[2]))
        if k in ('fut', 'set'):
            return (k, self.resolve(t[1]))
        return t

    def occurs(self, v, t):
        t = self.walk(t)
        return t == v or any(self.occurs(v, c) for c in children(t))

    def same(self, a, b, where):
        a, b = self.walk(a), self.walk(b)
        if a == b or ANY in (a, b):
            for x in (a, b):
                if x[0] == 'tv' and a != b:
                    self.bind[x] = ANY
            return
        if b[0] == 'tv' and a[0] != 'tv':
            a, b = b, a
        if a[0] == 'tv':
            if b[0] == 'tv':
                if a in self.numeric:
                    self.numeric.add(b)
            else:
                need(a not in self.numeric or b in (INT, RAT),
                     'type mismatch in %s: a number where %s is needed' % (where, show(b)))
                need(not self.occurs(a, b), 'infinite type in ' + where)
            self.bind[a] = b
            return
        ok = a[0] == b[0] and len(children(a)) == len(children(b)) \
            and a[0] != 'param' and (a[0] != 'data' or a[1] == b[1])
        if ok and a[0] in CHANNELS:
            ok = len(a[2]) == len(b[2])
        need(ok, 'type mismatch in %s: %s and %s'
             % (where, show(self.resolve(a)), show(self.resolve(b))))
        for x, y in zip(children(a), children(b)):
            self.same(x, y, where)

    def instance(self, params, callee, where):
        m = {}
        for p in params:
            m[p] = self.tv()
            if p[2]:
                self.nf_needs.append((m[p], where))
        self.pending.append((callee, m))
        return m

    def finish(self, where):
        for t in self.tvs:
            if self.walk(t) in self.numeric:
                self.bind[self.walk(t)] = INT
        for t in self.tvs:
            need(self.walk(t)[0] != 'tv', 'the type is not determined in ' + where)
        for t, w in self.nf_needs:
            t = self.resolve(t)
            need(self.name_free(t), '%s needs a name-free type, not %s' % (w, show(t)))
        for callee, m in self.pending:
            self.instances.append(
                (self.here, callee, {p: self.resolve(t) for p, t in m.items()}))

    # -- terms -------------------------------------------------------------

    def type_of(self, t, env, where):
        need(isinstance(t, dict), 'malformed term in ' + where)
        need('capability' not in t, 'a write capability stands as a value in ' + where)
        k = t.get('term')
        if k == 'var':
            e = env.vars.get(t['name'])
            need(e is not None, 'variable %s is not bound in %s' % (t['name'], where))
            need(e[0] == 'var', 'promise %s is used as a value in %s' % (t['name'], where))
            return e[2]
        if k == 'int':
            need(re.fullmatch(r'-?[0-9]+', str(t['value'])), 'malformed number')
            return self.tv(numeric=True)
        if k == 'rat':
            m = re.fullmatch(r'-?[0-9]+(?:/([0-9]+)|\.[0-9]+)?', str(t['value']))
            need(m and (m.group(1) is None or int(m.group(1)) != 0), 'malformed number')
            return RAT
        if k == 'string':
            return STRING
        if k == 'con':
            args = t.get('args') or []
            if t['name'] not in self.cons and namespace(t['name']) == 'std':
                for a in args:
                    self.type_of(a, env, where)
                return OUTCOME
            need(t['name'] in self.cons, 'unknown constructor %s' % t['name'])
            d, want = self.cons[t['name']]
            need(len(args) == len(want),
                 'constructor %s has a wrong number of arguments' % t['name'])
            params = self.data[d][0]
            m = {p: self.tv() for p in params}
            for p in params:
                if p[2]:
                    self.nf_needs.append((m[p], 'constructor ' + t['name']))
            for a, w in zip(args, want):
                self.same(self.type_of(a, env, where), subst(w, m), where)
            return ('data', d, tuple(m[p] for p in params))
        if k == 'name':
            e = env.names.get(t['name'])
            need(e is not None, 'name %s is not bound in %s' % (t['name'], where))
            return e[1]
        if k == 'end':
            e = env.names.get(t['name'])
            ty = e[1] if e else None
            if ty is None:
                v = env.vars.get(t['name'])
                need(v is not None and v[0] == 'var',
                     'channel %s is not bound in %s' % (t['name'], where))
                ty = v[2]
            need(ty[0] == 'ch', 'an end is taken of %s, which is no whole channel' % t['name'])
            need(t.get('pole') in ('send', 'receive'), 'malformed end')
            return ('snd' if t['pole'] == 'send' else 'rcv',) + ty[1:]
        if k == 'set':
            el = self.tv()
            for a in t.get('elements') or []:
                self.same(self.type_of(a, env, where), el, where)
            self.nf_needs.append((el, 'a set'))
            return set_of(el)
        if k == 'tuple':
            ts = [self.type_of(a, env, where) for a in tuple_parts(t)]
            need(ts, 'empty tuple in ' + where)
            ty = ts[-1]
            for x in reversed(ts[:-1]):
                ty = ('data', 'pair', (x, ty))
            return ty
        if k == 'ascription':
            ty = read_type(t['as'])
            self.well_formed(ty, self.scope, where)
            self.same(self.type_of(t['of'], env, where), ty, where)
            return ty
        raise Reject('unknown term in ' + where)

    # -- completeness ------------------------------------------------------

    def ids(self, t, env):
        """The variables of a term, as identities."""
        out = set()

        def go(t):
            k = t.get('term')
            if k == 'var' or k == 'end':
                e = env.vars.get(t['name'])
                if e is not None and not (k == 'end' and t['name'] in env.names):
                    out.add(e[1])
            elif k == 'ascription':
                go(t['of'])
            else:
                for a in tuple_parts(t):
                    go(a)
        go(t)
        return out

    def sets_complete(self, t, env, st, where):
        k = t.get('term')
        if k == 'set':
            need(st.complete(self.ids(t, env)),
                 'an element of a set is not complete in ' + where)
        elif k == 'ascription':
            self.sets_complete(t['of'], env, st, where)
        else:
            for a in tuple_parts(t):
                self.sets_complete(a, env, st, where)

    def complete(self, t, env, st, what):
        for v in self.ids(t, env):
            need(st.complete({v}), '%s is not complete in %s' % (env.label(v), what))

    def equate(self, a, b, env, st):
        a, b = strip(a), strip(b)
        if a.get('term') == b.get('term') == 'con' and a['name'] == b['name']:
            for x, y in zip(a.get('args') or [], b.get('args') or []):
                self.equate(x, y, env, st)
        else:
            st.link(self.ids(a, env), self.ids(b, env))

    # -- queries -----------------------------------------------------------

    def lookup(self, q, where):
        n = q['predicate']
        d = self.queries.get(n)
        if d is None and namespace(n) in RESERVED:
            k = len(q['args'])
            d = Decl(n, 'unknown', '?' * k, (ANY,) * k)
        need(d is not None, ('%s is a procedure, not a predicate' if n in self.procs
                             else 'unknown predicate %s') % n)
        need(len(d.types) == len(q['args']), '%s has a wrong number of arguments' % n)
        return d

    def query_types(self, q, env):
        where = q['predicate']
        d = self.lookup(q, where)
        m = self.instance(d.params, d.name, where)
        ts = []
        for a, t in zip(q['args'], d.types):
            ty = self.type_of(a, env, where)
            self.same(ty, subst(t, m), where)
            ts.append(ty)
        return d, ts

    def query_inputs(self, d, q, env, st):
        for i, (a, m) in enumerate(zip(q['args'], d.modes)):
            self.sets_complete(a, env, st, d.name)
            if m == '+' or (m == '?' and i == 0):
                self.complete(a, env, st, 'an input of ' + d.name)

    def query_vars(self, q, env):
        out = set()
        for a in q['args']:
            out |= self.ids(a, env)
        return out

    # -- pure goals ----------------------------------------------------------

    def goals(self, body, env, st):
        need(isinstance(body, list), 'malformed body of a predicate')
        for g in body:
            k = g.get('goal')
            self.begin()
            if k == 'exists':
                t = read_type(g['type'])
                self.well_formed(t, self.scope, self.here)
                env = env.with_var(g['variable'], t)
            elif k == 'unify':
                self.unify(g, env, st)
            elif k == 'call':
                q = g['query']
                d, _ = self.query_types(q, env)
                self.finish(d.name)
                self.query_inputs(d, q, env, st)
                st.add(self.query_vars(q, env))
                self.edges.append((self.here, d.name, False))
            elif k == 'not':
                q = g['query']
                d, _ = self.query_types(q, env)
                self.finish(d.name)
                for a in q['args']:
                    self.complete(a, env, st, 'the negation of ' + d.name)
                self.edges.append((self.here, d.name, True))
            elif k == 'aggregate':
                self.aggregate(g, env, st)
            else:
                raise Reject('unknown goal %s' % k)
        return env

    def unify(self, g, env, st):
        where = 'an equation'
        self.same(self.type_of(g['left'], env, where),
                  self.type_of(g['right'], env, where), where)
        self.finish(where)
        self.sets_complete(g['left'], env, st, where)
        self.sets_complete(g['right'], env, st, where)
        self.equate(g['left'], g['right'], env, st)

    def aggregate(self, g, env, st):
        op, q = g['aggregate'], g['query']
        need(op in ('count', 'sum', 'min', 'max'), 'unknown aggregate %s' % op)
        inner, own, types = env, [], []
        for v in g['tuple']:
            t = read_type(v['type'])
            self.well_formed(t, self.scope, op)
            need(self.name_free(t), '%s over %s, which is not name-free' % (op, show(t)))
            inner = inner.with_var(v['variable'], t)
            own.append(inner.vars[v['variable']][1])
            types.append(t)
        need(types, op + ' over an empty tuple')
        d, _ = self.query_types(q, inner)
        dest = self.type_of(g['destination'], env, op)
        if op == 'count':
            self.same(dest, INT, op)
        else:
            value = types[0]
            if len(types) > 1:
                r = self.walk(dest)
                if r != types[0] and r in types:
                    value = r
            if op == 'sum':
                need(value in (INT, RAT), 'sum over %s, which is no number' % show(value))
            self.same(dest, value, op)
        self.finish(op)
        used = self.query_vars(q, inner)
        for v in own:
            need(v in used, 'a variable of the tuple of %s does not occur in its query' % op)
        for v in used - set(own):
            need(st.complete({v}), '%s is not complete in %s' % (inner.label(v), op))
        self.query_inputs(d, q, inner, st)
        self.sets_complete(g['destination'], env, st, op)
        st.add(self.ids(g['destination'], env))
        self.edges.append((self.here, d.name, True))

    # -- processes -----------------------------------------------------------
    # returns (promises used, variables complete at the end)

    def process(self, p, env, st):
        need(isinstance(p, dict), 'malformed process')
        k = p.get('process')
        if k == '0':
            return frozenset(), st.closed()
        self.begin()
        if k == 'act':
            return self.action(p['act'], p['then'], env, st)
        if k == 'exists':
            t = read_type(p['type'])
            self.well_formed(t, self.scope, self.here)
            return self.process(p['in'], env.with_var(p['variable'], t), st)
        if k == 'if':
            q = p['query']
            d, _ = self.query_types(q, env)
            self.finish(d.name)
            self.query_inputs(d, q, env, st)
            yes = st.copy()
            yes.add(self.query_vars(q, env))
            return self.branches(self.process(p['then'], env, yes),
                                 self.process(p['else'], env, st.copy()), env)
        if k == 'par':
            u1, c1 = self.process(p['left'], env, st.copy())
            u2, c2 = self.process(p['right'], env, st.copy())
            for v in u1 & u2:
                raise Reject('promise %s is used twice' % env.label(v))
            return u1 | u2, c1 | c2
        if k == 'on':
            e2, got = self.reception(p, env, st, 'on')
            yes = st.copy()
            yes.add({e2.vars[p['variable']][1]})
            a = self.consumed(self.process(p['then'], e2, yes), got, e2)
            return self.branches(a, self.process(p['else'], env, st.copy()), env)
        if k == 'new channel':
            t = read_type(p['payload'])
            proms = tuple(read_type(x.get('promise', x) if isinstance(x, dict) else x)
                          for x in p.get('promises') or [])
            ty = ('ch', t, proms)
            self.well_formed(ty, self.scope, 'channel ' + p['name'])
            c = p.get('capacity', 1)
            need(c is None or (isinstance(c, (int, str)) and int(c) >= 1),
                 'channel %s has no room' % p['name'])
            return self.process(p['in'], env.with_name(p['name'], ty), st)
        if k == 'new future':
            t = read_type(p['type'])
            self.well_formed(t, self.scope, 'future ' + p['name'])
            e2 = env.with_name(p['name'], ('fut', t))
            return self.consumed(self.process(p['in'], e2, st), [e2.names[p['name']][0]], e2)
        raise Reject('unknown process %s' % k)

    def branches(self, a, b, env):
        for v in a[0] ^ b[0]:
            raise Reject('promise %s is used in one branch only' % env.label(v))
        return a[0], a[1] & b[1]

    def consumed(self, result, promises, env):
        used, done = result
        for v in promises:
            need(v in used, 'promise %s is not used' % env.label(v))
        return used - set(promises), done

    def capability(self, c, env, where):
        """The identity and the type of a write capability."""
        need(isinstance(c, dict) and 'capability' in c, 'a promise is needed in ' + where)
        n = c['name']
        if c['capability'] == 'future':
            e = env.names.get(n)
            need(e is not None, 'future %s is not bound in %s' % (n, where))
            need(e[1][0] == 'fut', '%s is no future in %s' % (n, where))
            return e[0], e[1][1]
        e = env.vars.get(n)
        need(e is not None, 'promise %s is not bound in %s' % (n, where))
        need(e[0] == 'prom', '%s is no promise in %s' % (n, where))
        return e[1], e[2]

    def reception(self, a, env, st, where):
        ty = self.walk(self.type_of(a['channel'], env, where))
        need(ty[0] in ('ch', 'rcv'), '%s on %s' % (where, show(ty)))
        self.finish(where)
        self.complete(a['channel'], env, st, where)
        proms = a.get('promises') or []
        need(len(proms) == len(ty[2]),
             '%s binds a wrong number of promises' % where)
        need(len(set(proms)) == len(proms) and a['variable'] not in proms,
             '%s binds a variable twice' % where)
        env = env.with_var(a['variable'], ty[1])
        got = []
        for n, t in zip(proms, ty[2]):
            env = env.with_var(n, t, 'prom')
            got.append(env.vars[n][1])
        return env, got

    def action(self, a, then, env, st):
        k = a.get('action')
        used = []
        got = []
        if k == 'send':
            ty = self.walk(self.type_of(a['channel'], env, k))
            need(ty[0] in ('ch', 'snd'), 'send on ' + show(ty))
            self.same(self.type_of(a['value'], env, k), ty[1], k)
            caps = a.get('capabilities') or []
            need(len(caps) == len(ty[2]), 'send carries a wrong number of promises')
            for c, t in zip(caps, ty[2]):
                v, tc = self.capability(c, env, k)
                self.same(tc, t, k)
                used.append(v)
            self.finish(k)
            self.complete(a['channel'], env, st, k)
            self.sets_complete(a['value'], env, st, k)
            self.complete(a['value'], env, st, k)
        elif k == 'receive':
            env, got = self.reception(a, env, st, k)
            st.add({env.vars[a['variable']][1]})
        elif k == 'unify':
            self.unify(a, env, st)
        elif k == 'resolve':
            v, t = self.capability(a['promise'], env, k)
            self.same(self.type_of(a['value'], env, k), t, k)
            self.finish(k)
            self.complete(a['value'], env, st, k)
            used.append(v)
        elif k == 'wait':
            ty = self.walk(self.type_of(a['future'], env, k))
            need(ty[0] == 'fut', 'wait on ' + show(ty))
            self.finish(k)
            self.complete(a['future'], env, st, k)
            env = env.with_var(a['variable'], ty[1])
            st.add({env.vars[a['variable']][1]})
        elif k in ('call', 'spawn', 'group'):
            self.invoke(k, a, env, st, used)
        elif k == 'once':
            q = a['query']
            d, _ = self.query_types(q, env)
            self.finish(d.name)
            self.query_inputs(d, q, env, st)
            st.add(self.query_vars(q, env))
        elif k == 'all':
            self.all(a, env, st)
        else:
            raise Reject('unknown action %s' % k)
        for i, v in enumerate(used):
            need(v not in used[:i], 'promise %s is used twice' % env.label(v))
        later, done = self.consumed(self.process(then, env, st), got, env)
        for v in used:
            need(v not in later, 'promise %s is used twice' % env.label(v))
        return later | frozenset(used), done

    def invoke(self, k, a, env, st, used):
        n = a['procedure']
        d = self.procs.get(n)
        need(d is not None, ('%s is a predicate, not a procedure' if n in self.queries
                             else 'unknown procedure %s') % n)
        need(len(a['args']) == len(d.types), '%s has a wrong number of arguments' % n)
        m = self.instance(d.params, '!' + n, n)
        for x, mode, t in zip(a['args'], d.modes, d.types):
            if mode == '!':
                v, tc = self.capability(x, env, n)
                self.same(tc, subst(t, m), n)
                used.append(v)
            else:
                self.same(self.type_of(x, env, n), subst(t, m), n)
        if k == 'group':
            v, tc = self.capability(a['outcome'], env, k)
            self.same(tc, OUTCOME, k)
            used.append(v)
        self.finish(n)
        outputs = set()
        for x, mode in zip(a['args'], d.modes):
            if mode == '!':
                continue
            self.sets_complete(x, env, st, n)
            if mode == '+':
                self.complete(x, env, st, 'an input of ' + n)
            else:
                need(k == 'call', '%s of %s, which has an output' % (k, n))
                outputs |= self.ids(x, env)
        st.add(outputs)

    def all(self, a, env, st):
        q, form = a['query'], a.get('form')
        need(form in ('all', 'tabled all', '@gpu all'), 'unknown form of all')
        d, ts = self.query_types(q, env)
        el = self.type_of(a['template'], env, 'all')
        self.nf_needs.append((el, 'the set of all'))
        self.same(self.type_of(a['destination'], env, 'all'), set_of(el), 'all')
        self.finish(form)
        self.query_inputs(d, q, env, st)
        inner = st.copy()
        inner.add(self.query_vars(q, env))
        self.complete(a['template'], env, inner, 'the template of all')
        self.sets_complete(a['destination'], env, st, 'all')
        dest = self.ids(a['destination'], env)
        for v in dest & ((self.query_vars(q, env) | self.ids(a['template'], env))):
            need(st.complete({v}),
                 '%s is the destination of all and occurs in its query' % env.label(v))
        st.add(dest)
        if form != 'all':
            self.bulk.append((d.name, [self.resolve(t) for t in ts], form))

    # -- whole program ---------------------------------------------------------

    def read_signature(self, d, kind):
        modes, types = '', []
        for p in d['signature']:
            if 'promise' in p and 'mode' not in p:
                need(kind == 'procedure', '%s %s has a promise' % (kind, d['name']))
                modes += '!'
                types.append(read_type(p['promise']))
            else:
                need(p.get('mode') in ('+', '-'), 'malformed mode in %s' % d['name'])
                modes += p['mode']
                types.append(read_type(p['type']))
        return Decl(d['name'], kind, modes, tuple(types), d.get('clauses') or [])

    def run(self):
        j = self.j
        a, b = ('param', '$a', False), ('param', '$b', False)
        self.add_data('list', (a,), [('nil', ()), ('cons', (a, ('data', 'list', (a,))))])
        self.add_data('pair', (a, b), [('pair', (a, b))])
        self.add_data('std::outcome', (), [('std::done', ())])
        for d in j.get('data') or []:
            self.not_reserved(d['name'])
            params = tuple(('param', p['name'], bool(p.get('name_free')))
                           for p in d.get('parameters') or [])
            alts = [(c['constructor'], tuple(read_type(t) for t in c.get('args') or []))
                    for c in d.get('alternatives') or []]
            for c, _ in alts:
                self.not_reserved(c)
            self.add_data(d['name'], params, alts)
        self.solve_data_nf()
        growth = []
        for n, (params, alts) in self.data.items():
            for c, args in alts:
                for t in args:
                    self.well_formed(t, params, 'type ' + n)
                    self.data_edges(n, t, growth)
        no_growth(growth, 'type')

        for n, (modes, types, _) in BUILTINS.items():
            self.queries[n] = Decl(n, 'builtin', modes, types)
        seen = set(BUILTINS)
        decls = []
        for key, kind in (('predicates', 'predicate'), ('tables', 'table'),
                          ('procedures', 'procedure')):
            for d in j.get(key) or []:
                n = d['name']
                self.not_reserved(n)
                need(n not in seen, '%s is declared twice' % n)
                seen.add(n)
                x = self.read_signature(d, kind)
                for t in x.types:
                    self.well_formed(t, () if kind == 'table' else None, n)
                (self.procs if kind == 'procedure' else self.queries)[n] = x
                decls.append((x, d))
        top = Env()
        for e in j.get('ext') or []:
            n = e['name']
            need(n not in top.names, 'ext %s is declared twice' % n)
            ty = ('ch', read_type(e['type']),
                  tuple(read_type(p.get('promise', p)) for p in e.get('promises') or []))
            self.well_formed(ty, (), 'ext ' + n)
            need(self.name_free(ty[1]), 'ext %s carries names' % n)
            top = top.with_name(n, ty)

        for x, d in decls:
            self.here = x.name if x.kind != 'procedure' else '!' + x.name
            self.scope = tuple(x.params)
            if x.kind == 'table':
                self.table(x, d.get('rows') or [])
                continue
            for c in x.clauses:
                self.clause(x, c, top)
        self.here, self.scope = 'main', ()
        self.process(j['main'], top, State())

        self.stratified()
        growth = []
        for caller, callee, m in self.instances:
            for p, t in m.items():
                for q in params_of(t):
                    growth.append(((caller, q), (callee, p), t != q))
        no_growth(growth, 'definition')
        for name, types, form in self.bulk:
            self.suited(name, types, form)

    def not_reserved(self, n):
        need(isinstance(n, str) and n, 'a name is missing')
        need(namespace(n) not in RESERVED, '%s stands in a reserved name space' % n)

    def data_edges(self, n, t, out):
        if t[0] == 'data':
            for p, a in zip(self.data[t[1]][0], t[2]):
                for q in params_of(a):
                    out.append(((n, q), (t[1], p), a != q))
        for c in children(t):
            self.data_edges(n, c, out)

    def table(self, x, rows):
        for t in x.types:
            need(self.name_free(t), 'table %s holds names' % x.name)
        for r in rows:
            need(len(r) == len(x.types), 'a row of %s has a wrong length' % x.name)
            self.begin()
            for a, t in zip(r, x.types):
                self.same(self.type_of(a, Env(), 'a row of ' + x.name), t,
                          'a row of ' + x.name)
            self.finish('a row of ' + x.name)

    def clause(self, x, c, top):
        ps = c['parameters']
        need(len(ps) == len(x.types), 'a clause of %s has a wrong number of parameters' % x.name)
        need(len(set(ps)) == len(ps), 'a clause of %s has a parameter twice' % x.name)
        env, st = top, State()
        promises, outputs = [], []
        for n, m, t in zip(ps, x.modes, x.types):
            env = env.with_var(n, t, 'prom' if m == '!' else 'var')
            v = env.vars[n][1]
            if m == '+':
                st.add({v})
            (promises if m == '!' else outputs if m == '-' else []).append(v)
        if x.kind == 'procedure':
            _, done = self.consumed(self.process(c['body'], env, st), promises, env)
        else:
            self.goals(c['body'], env, st)
            done = st.closed()
        for v in outputs:
            need(v in done, 'output %s of %s is not complete' % (env.label(v), x.name))

    def stratified(self):
        comp = components([(a, b) for a, b, _ in self.edges])
        for a, b, neg in self.edges:
            need(not (neg and comp[a] == comp[b]),
                 '%s depends on itself through a negation or an aggregate' % a)
        self.comp = comp

    # -- predicates that can be computed as whole relations ---------------------

    def suited(self, name, types, form):
        for t in types:
            need(self.name_free(t), '%s over names' % form)
        todo, seen = [name], set()
        loops = {(a, b) for a, b, _ in self.edges if self.comp[a] == self.comp[b]}
        while todo:
            n = todo.pop()
            if n in seen or n not in self.queries:
                continue
            seen.add(n)
            d = self.queries[n]
            if d.kind != 'predicate':
                continue
            for t in d.types:
                need(self.name_free(subst(t, {p: INT for p in d.params})),
                     '%s holds names and is not suited to %s' % (n, form))
            for c in d.clauses:
                todo += self.suited_clause(d, c, form, loops)

    def suited_clause(self, d, c, form, loops):
        """Range restriction without regard to the order; no new values in a recursion."""
        why = '%s is not suited to %s: ' % (d.name, form)
        env, relations = Env(), set()
        for n, m, t in zip(c['parameters'], d.modes, d.types):
            env = env.with_var(n, t)
            if m == '+' and t[0] == 'set':
                relations.add(env.vars[n][1])
        steps, called, recursive, everything = [], [], False, set()
        for g in c['body']:
            k = g['goal']
            if k == 'exists':
                env = env.with_var(g['variable'], read_type(g['type']))
                continue
            if k != 'unify':
                n = g['query']['predicate']
                called.append(n)
                recursive = recursive or (d.name, n) in loops
            steps.append((g, env))
        st = State()

        def bound(t, e, allow=False):
            vs = self.ids(t, e)
            return all(st.complete({v}) or (allow and v in relations) for v in vs)

        for g, e in steps:
            if g['goal'] == 'unify':
                sides = [strip(g['left']), strip(g['right'])]
                for s in sides:
                    need(not (self.ids(s, e) & relations),
                         why + 'a relation is used as a value')
        waiting, progress = list(steps), True
        while progress:
            progress = False
            for item in list(waiting):
                g, e = item
                k = g['goal']
                if k == 'unify':
                    l, r = g['left'], g['right']
                    bl, br = bound(l, e), bound(r, e)
                    if not (bl or br):
                        continue
                    for side, other in ((l, bl and not br), (r, br and not bl)):
                        need(not (recursive and other and compound(side)
                                  and self.ids(side, e)),
                             why + 'new terms are built in a recursion')
                    st.add(self.ids(l, e) | self.ids(r, e))
                else:
                    q = g['query']
                    callee = self.queries.get(q['predicate'])
                    args = q['args']
                    kind = callee.kind if callee else 'unknown'
                    if k == 'not':
                        if not all(bound(a, e, rel_position(callee, i))
                                   for i, a in enumerate(args)):
                            continue
                    elif k == 'aggregate':
                        e2 = e
                        for v in g['tuple']:
                            e2 = e2.with_var(v['variable'], read_type(v['type']))
                        outer = set()
                        for i, a in enumerate(args):
                            vs = self.ids(a, e2)
                            outer |= vs - relations if rel_position(callee, i) else vs
                        own = {e2.vars[v['variable']][1] for v in g['tuple']}
                        if not st.complete(outer - own):
                            continue
                        st.add(self.ids(g['destination'], e))
                    elif kind in ('builtin', 'unknown'):
                        modes = callee.modes if callee else '+' * (len(args) - 1) + '-'
                        ready = all(bound(a, e, rel_position(callee, i))
                                    for i, (a, m) in enumerate(zip(args, modes)) if m == '+')
                        if not ready:
                            continue
                        if recursive:
                            need(kind == 'builtin' and BUILTINS[callee.name][2] != 'make',
                                 why + '%s computes values in a recursion' % q['predicate'])
                        for a, m in zip(args, modes):
                            if m != '+':
                                st.add(self.ids(a, e))
                    else:
                        if not all(bound(a, e, True) for i, a in enumerate(args)
                                   if rel_position(callee, i)):
                            continue
                        for i, (a, m) in enumerate(zip(args, callee.modes)):
                            need(not (recursive and m == '+' and compound(strip(a))
                                      and self.ids(a, e)),
                                 why + 'new terms are built in a recursion')
                            if not rel_position(callee, i):
                                st.add(self.ids(a, e))
                waiting.remove(item)
                progress = True
        if waiting:
            g = waiting[0][0]
            raise Reject(why + 'a variable of %s is bound by no relation'
                         % (g['query']['predicate'] if 'query' in g else 'an equation'))
        for n in c['parameters']:
            v = env.vars[n][1]
            need(v in relations or st.complete({v}),
                 why + 'parameter %s is bound by no relation' % n)
        return called


def rel_position(d, i):
    """A position that takes a whole relation: an input of a set type."""
    if d is None or (d.kind == 'builtin' and d.name != 'member'):
        return False
    return d.modes[i] == '+' and d.types[i][0] == 'set'


def tuple_parts(t):
    for k in ('args', 'elements', 'tuple', 'items', 'of'):
        if isinstance(t.get(k), list):
            return t[k]
    return []


def strip(t):
    while t.get('term') == 'ascription':
        t = t['of']
    return t


def compound(t):
    return strip(t).get('term') in ('con', 'tuple', 'set') and bool(tuple_parts(strip(t)))


class Env:
    count = 0

    def __init__(self, vars=None, names=None, labels=None):
        self.vars = vars or {}      # name -> (kind, identity, type)
        self.names = names or {}    # name -> (identity, type)
        self.labels = labels if labels is not None else {}

    def _new(self, n):
        Env.count += 1
        self.labels[Env.count] = n
        return Env.count

    def with_var(self, n, t, kind='var'):
        need(isinstance(n, str) and n, 'a binder is missing')
        v = dict(self.vars)
        v[n] = (kind, self._new(n), t)
        return Env(v, self.names, self.labels)

    def with_name(self, n, t):
        need(isinstance(n, str) and n, 'a binder is missing')
        m = dict(self.names)
        m[n] = (self._new(n), t)
        return Env(self.vars, m, self.labels)

    def label(self, v):
        return self.labels.get(v, '?')


class State:
    """Which variables are complete, and which become so together."""

    def __init__(self, done=(), links=()):
        self.done, self.links = set(done), list(links)

    def copy(self):
        return State(self.done, self.links)

    def add(self, vs):
        if vs <= self.done:
            return
        self.done |= vs
        self.close()

    def link(self, a, b):
        self.links.append((frozenset(a), frozenset(b)))
        self.close()

    def close(self):
        changed = True
        while changed:
            changed, rest = False, []
            for a, b in self.links:
                if a <= self.done or b <= self.done:
                    if not (a <= self.done and b <= self.done):
                        self.done |= a | b
                        changed = True
                else:
                    rest.append((a, b))
            self.links = rest

    def complete(self, vs):
        return vs <= self.done

    def closed(self):
        return frozenset(self.done)


def components(edges):
    """node -> number of its strongly connected component (iterative Tarjan)."""
    succ = {}
    for a, b in edges:
        succ.setdefault(a, []).append(b)
        succ.setdefault(b, [])
    index, low, comp, stack, on = {}, {}, {}, [], set()
    for root in succ:
        if root in index:
            continue
        work = [(root, iter(succ[root]))]
        index[root] = low[root] = len(index)
        stack.append(root)
        on.add(root)
        while work:
            n, it = work[-1]
            for m in it:
                if m not in index:
                    index[m] = low[m] = len(index)
                    stack.append(m)
                    on.add(m)
                    work.append((m, iter(succ[m])))
                    break
                if m in on:
                    low[n] = min(low[n], index[m])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[n])
                if low[n] == index[n]:
                    while True:
                        m = stack.pop()
                        on.discard(m)
                        comp[m] = n
                        if m == n:
                            break
    return comp


def no_growth(edges, what):
    comp = components([(a, b) for a, b, _ in edges])
    for a, b, grows in edges:
        need(not (grows and comp[a] == comp[b]),
             '%s %s needs ever larger type instances of itself' % (what, a[0].lstrip('!')))


def verdict(path):
    try:
        with open(path, encoding='utf-8') as f:
            program = json.load(f)
        Checker(program).run()
        return 'accept', ''
    except Reject as e:
        return 'reject', str(e)
    except RecursionError:
        return 'reject', 'the program is nested too deeply'
    except OSError as e:
        return 'reject', 'cannot be read: %s' % (e.strerror or 'error')
    except Exception as e:
        return 'reject', 'malformed program (%s)' % type(e).__name__


def main():
    for path in sys.argv[1:]:
        v, why = verdict(path)
        name = os.path.splitext(os.path.basename(path))[0]
        line = name + '\t' + v + ('\t' + ' '.join(why.split()) if v == 'reject' else '\t')
        sys.stdout.buffer.write((line + '\n').encode('utf-8', 'replace'))
    sys.stdout.flush()


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    threading.stack_size(512 * 1024 * 1024)
    t = threading.Thread(target=main)
    t.start()
    t.join()
