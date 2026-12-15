% case: N53
% source: specification §2.6
% The specification calls the second variable `c`, which the shared declarations of N19 to
% N55 also declare as a constant of `node`; the symbol classes are disjoint (§1.1), so it
% is `k` here (E4, spec/ERRATA.md).
% expect: accept
data node = a | b | c | d
table weight : −node × −int
pred cost : −node × −int
cost(x, k) :- (∃w:int) weight(x, w) . int::mul(w, 2, k) . 0
main = (∃s:set(int)) (∃x:node) (∃k:int) (s = tabled all(k : cost(x, k))) . 0
