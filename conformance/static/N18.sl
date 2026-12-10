% case: N18
% source: specification §2.6
% expect: reject
% reason: not GPU-eligible
table item : −int   rows (1), (2)
pred nxt : −int × −int
nxt(x, y) :- item(x) . int::add(x, 1, y) . 0
main = (∃s:set(int)) (∃x:int) (∃y:int) (s = tabled all(y : nxt(x, y))) . 0
