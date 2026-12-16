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
