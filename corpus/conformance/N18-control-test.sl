% case: N18-control-test
% source: specification §2.6 (N18 with a test in place of the arithmetic)
% expect: accept
table item : −int   rows (1), (2)
pred nxt : −int × −int
nxt(x, y) :- item(x) . ord::lt(x, 5) . (y = x) . 0
main = (∃s:set(int)) (∃x:int) (∃y:int) (s = tabled all(y : nxt(x, y))) . 0
