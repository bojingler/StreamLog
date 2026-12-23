% case: N18-control-all
% source: specification §2.6 (N18 with `all`)
% expect: accept
table item : −int   rows (1), (2)
pred nxt : −int × −int
nxt(x, y) :- item(x) . int::add(x, 1, y) . 0
main = (∃s:set(int)) (∃x:int) (∃y:int) (s = all(y : nxt(x, y))) . 0
