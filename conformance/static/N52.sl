% case: N52
% source: specification §2.6
% expect: reject
% reason: computes a value with `int::add`, and its group is recursive
pred n : −int
n(x) :- (x = 0) . 0
n(x) :- (∃y:int) n(y) . int::add(y, 1, x) . 0
main = (∃s:set(int)) (∃x:int) (s = tabled all(x : n(x))) . 0
