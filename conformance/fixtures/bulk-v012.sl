% Fixture of specification §5.1, the additions of v0.12 for G22–G33 (negated calls,
% aggregates, computed values and relation arguments). The runner reads it after
% fixtures/bulk.sl. In `dbl` the specification calls the second parameter `c`, which is a
% constant of `node`; the symbol classes are disjoint (§1.1), so it is `k` here (E4).
Ext: reportn : ch(set(pair(node, int))),  reporti : ch(set(int))

table wt : −node × −node × −int      rows (a,b,3), (a,c,3), (b,c,5)

pred src : −node
src(x) :- (∃y:node) edge(x, y) . 0
pred dst : −node
dst(y) :- (∃x:node) edge(x, y) . 0

pred root : −node
root(x) :- src(x) . ¬dst(x) . 0
pred nopath : −node × −node
nopath(x, y) :- src(x) . dst(y) . ¬path(x, y) . 0
pred far : −node
far(x) :- dst(x) . ¬reach(a, x) . 0

pred deg : −node × −int
deg(x, n) :- dst(x) . (n = count{y:node | edge(x, y)}) . 0
pred total : −node × −int
total(x, n) :- src(x) . (n = sum{v:int, y:node | wt(x, y, v)}) . 0
pred least : −node × −node
least(x, m) :- dst(x) . (m = min{y:node | edge(x, y)}) . 0
pred first : −string
first(m) :- (m = min{v:string | word(v)}) . 0
pred two : −node
two(x) :- edge(a, x) . 0
two(x) :- edge(b, x) . 0
pred ntwo : −int
ntwo(n) :- (n = count{x:node | two(x)}) . 0

pred dbl : −node × −int
dbl(x, k) :- (∃y:node) (∃v:int) wt(x, y, v) . int::mul(v, 2, k) . 0

pred hop : +set(pair(node, node)) × −node × −node
hop(e, x, y) :- member(pair(x, y), e) . 0
hop(e, x, y) :- (∃z:node) member(pair(x, z), e) . hop(e, z, y) . 0
pred fresh : +set(node) × −node
fresh(den, x) :- dst(x) . ¬member(x, den) . 0
