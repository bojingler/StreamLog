% case: P04-not-computing
% expect: accept
table e : −int × −int
e = {(1, 2)}
pred r : −int × −int
r(x, y) :- e(x, y) . 0
r(x, y) :- (∃z:int) r(x, z) . e(z, y) . ¬int::add(x, 1, 3) . 0
main = (∃s:set(int)) (s = tabled all(x : r(x, 2))) . 0
