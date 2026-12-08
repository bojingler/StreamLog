% case: N11
% source: specification §2.6
% expect: reject
% reason: declared by `table`
table t : −int   rows (1)
t(x) :- (x = 2) . 0
main = 0
