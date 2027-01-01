% case: P13-local-set
% expect: reject
pred two : −set(int)
two(s) :- (s = {1, 2}) . 0
pred p : −int
p(x) :- (∃s:set(int)) two(s) . member(x, s) . 0
main = (∃s:set(int)) (∃x:int) (s = tabled all(x : p(x))) . 0
