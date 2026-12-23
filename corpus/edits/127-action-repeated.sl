% Fixture of specification §5.3 (behavioural controls).
Ext: out : ch(int),  outq : ch(rat),  outl : ch(list(int))

table item : −int          rows (2), (1)
pred  two  : −int
two(x) :- item(x) . (x = 2) . 0
pred  absent : −int
absent(x) :- item(x) . (x = 3) . 0
pred  lead : −int
lead(x) :- (x = 4) . 0
lead(x) :- lead(x) . 0
pred  pick2 : +set(int) × −int
pick2(s, x) :- member(x, s) . (x = 2) . 0
pred  big : −int
big(x) :- item(x) . ord::lt(1, x) . 0
pred  between : +int × +int × −int
between(l, h, x) :- ord::le(l, h) . (x = l) . 0
between(l, h, x) :- ord::lt(l, h) . (∃m:int) int::add(l, 1, m) . between(m, h, x) . 0
pred  sum : +list(int) × −int
sum(l, n) :- (l = nil) . (n = 0) . 0
sum(l, n) :- (∃h:int) (∃t:list(int)) (l = cons(h, t)) . (∃m:int) sum(t, m) . int::add(h, m, n) . 0
pred  len : +list(α) × −int
len(l, n) :- (l = nil) . (n = 0) . 0
len(l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) len(t, m) . int::add(m, 1, n) . 0
proc  fwd : +ch(α) × +ch(α)
fwd(i, o) :- i(x) . o⟨x⟩ . 0

% Fixture of specification §5.3, the additions of v0.12 for B28–B34 (negated calls and
% aggregates). The runner reads it after fixtures/controls.sl.
pred  lacks : +int
lacks(x) :- ¬item(x) . 0
pred  nolead : +int
nolead(x) :- ¬lead(x) . 0
pred  above : +int × −int
above(l, x) :- item(x) . ord::lt(l, x) . 0
pred  nabove : +int × −int
nabove(l, n) :- (n = count{x:int | above(l, x)}) . 0
pred  lowest : +int × −int
lowest(l, m) :- (m = min{x:int | above(l, x)}) . 0
table cost : −int × −int       rows (1,3), (2,3)
pred  tot : −int
tot(n) :- (n = sum{v:int, k:int | cost(k, v)}) . 0
pred  costv : −int
costv(v) :- (∃k:int) cost(k, v) . 0
pred  totv : −int
totv(n) :- (n = sum{v:int | costv(v)}) . 0
pred  sumq : +set(rat) × −rat
sumq(s, q) :- (q = sum{w:rat | member(w, s)}) . 0

main =  (∃q:rat) once sumq({1/2, 1/3, 2/4}, q) . outq⟨q⟩ . (∃z:rat) once sumq({}, z) . (∃z:rat) once sumq({}, z) . outq⟨z⟩ . 0
