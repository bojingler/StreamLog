% case: P06-set-in-flat
% expect: reject
pred p : −int
p(x) :- member(x, {1, 2}) . 0
main = (∃s:set(int)) (∃x:int) (s = tabled all(x : p(x))) . 0
