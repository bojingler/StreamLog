% case: N56
% source: specification §2.6 (v0.12.1, erratum E2)
% expect: reject
% reason: does not occur in the atom of the aggregate
table item : −int   rows (1), (2)
pred kk : −int
kk(n) :- (n = count{y:int, w:int | item(y)}) . 0
main = 0
