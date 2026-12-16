% case: N18
% source: specification §2.6
% A control since v0.12.1 (erratum E3): `nxt` is flat, its group is not recursive, so the
% computing built-in `int::add` is allowed (§3.6).
% expect: accept
table item : −int   rows (1), (2)
pred nxt : −int × −int
nxt(x, y) :- item(x) . int::add(x, 1, y) . 0
main = (∃s:set(int)) (∃x:int) (∃y:int) (s = tabled all(y : nxt(x, y))) . 0
