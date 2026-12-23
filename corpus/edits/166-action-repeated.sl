% Fixture of specification §5.1 (backend conformance).
data node  = a | b | c | d
data boxed = box(node)
data arg   = wrap(set(node)) | plain
Ext: report : ch(set(node)),  report2 : ch(set(node)),  reportb : ch(set(boxed)),  reportp : ch(set(pair(node, node))),
     reports : ch(set(string))

table edge : −node × −node          rows (a,b), (a,c), (b,c), (c,d)
table rel  : −node × −node          rows (a,a), (a,b), (b,b), (c,d)
table cyc  : −node × −node          rows (a,b), (b,a)
table tag  : −arg                   row  (plain)
% The rows of `word` are written and loaded in the order "Z", "a", "B".
table word : −string                rows ("Z"), ("a"), ("B")

pred path : −node × −node
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0

pred reach : −node × −node
reach(x, y) :- cyc(x, y) . 0
reach(x, y) :- (∃z:node) cyc(x, z) . reach(z, y) . 0

pred nos : −set(node)

pred copy : +set(node) × −set(node)
copy(i, o) :- (o = i) . 0

pred up : −node × −node
up(x, y) :- cyc(x, y) . ord::lt(x, y) . 0

pred early : −string
early(w) :- word(w) . ord::lt(w, "a") . 0

% Fixture of specification §5.1, the additions of v0.12 for G22–G33 (negated calls,
% aggregates, computed values and relation arguments). The runner reads it after
% fixtures/bulk.sl.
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
dbl(x, n) :- (∃y:node) (∃v:int) wt(x, y, v) . int::mul(v, 2, n) . int::mul(v, 2, n) . 0

pred hop : +set(pair(node, node)) × −node × −node
hop(e, x, y) :- member(pair(x, y), e) . 0
hop(e, x, y) :- (∃z:node) member(pair(x, z), e) . hop(e, z, y) . 0
pred fresh : +set(node) × −node
fresh(den, x) :- dst(x) . ¬member(x, den) . 0

% case: G32 (specification §5.1, v0.12), over fixtures/bulk.sl and fixtures/bulk-v012.sl; for tabled all and @gpu all.
% Two tasks ask the same predicate at two different relations, with the scripts of G12. Batch-shape set: {(L,1), (R,1)}.
% Each script is also run with the two commits swapped (the primed scripts).
% batch-shape: {(L,1), (R,1)}
% labels: L R
% script σ_L: release(L) reach(L,1) release(R) reach(R,1) commit(L,1) commit(R,1) release(L) release(R)
% events σ_L: report!{b,c} report2!{a,b} ✓
% script σ_R: release(L) reach(L,1) release(R) reach(R,1) commit(L,1) commit(R,1) release(R) release(L)
% events σ_R: report2!{a,b} report!{b,c} ✓
% script σ_L': release(L) reach(L,1) release(R) reach(R,1) commit(R,1) commit(L,1) release(L) release(R)
% events σ_L': report!{b,c} report2!{a,b} ✓
% script σ_R': release(L) reach(L,1) release(R) reach(R,1) commit(R,1) commit(L,1) release(R) release(L)
% events σ_R': report2!{a,b} report!{b,c} ✓
main =   (∃s:set(node)) (∃y:node) (s = tabled all(y : hop({pair(a,b), pair(b,c)}, a, y))) . report⟨s⟩ . 0
       | (∃s:set(node)) (∃y:node) (s = tabled all(y : hop({pair(a,b), pair(b,a)}, a, y))) . report2⟨s⟩ . 0
