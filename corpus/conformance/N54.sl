% case: N54
% source: specification §2.6
% expect: accept
data node = a | b | c | d
pred hop : +set(pair(node, node)) × −node × −node
hop(e, x, y) :- member(pair(x, y), e) . 0
hop(e, x, y) :- (∃z:node) member(pair(x, z), e) . hop(e, z, y) . 0
main = (∃s:set(node)) (∃y:node) (s = tabled all(y : hop({pair(a, b)}, a, y))) . 0
