% case: N53
% source: specification §2.6
% expect: accept
data node = a | b | c | d
table weight : −node × −int
pred cost : −node × −int
cost(x, k) :- (∃w:int) weight(x, w) . int::mul(w, 2, k) . 0
main = (∃s:set(int)) (∃x:node) (∃k:int) (s = tabled all(k : cost(x, k))) . 0
