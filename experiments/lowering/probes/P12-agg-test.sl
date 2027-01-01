% case: P12-agg-test
% expect: reject
pred p : −int
p(n) :- (n = count{x:int | int::add(x, 1, 3)}) . 0
main = (∃s:set(int)) (∃x:int) (s = tabled all(x : p(x))) . 0
