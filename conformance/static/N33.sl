% case: N33
% source: specification §2.6
% expect: reject
% reason: not a literal
pred z : −rat
z(q) :- (q = 1/0) . 0
main = 0
