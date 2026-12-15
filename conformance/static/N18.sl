% case: N18
% source: specification §2.6
% erratum: E3 (spec/ERRATA.md). §2.6 of v0.12 keeps the verdict of v0.11, reject, but by
% §3.6 of v0.12 `nxt` is flat: its group is not recursive, so the computing built-in
% `int::add` is allowed, exactly as for `cost` in N53, which v0.12 accepts. The checker
% follows §3.6; reported to the author on 2026-12-15.
% expect: accept
table item : −int   rows (1), (2)
pred nxt : −int × −int
nxt(x, y) :- item(x) . int::add(x, 1, y) . 0
main = (∃s:set(int)) (∃x:int) (∃y:int) (s = tabled all(y : nxt(x, y))) . 0
