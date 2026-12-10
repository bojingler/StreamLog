% case: N35
% source: specification §2.6
% expect: reject
% reason: not in scope
pred e : −int
e(n) :- (∃l:list(α)) (l = nil) . (n = 0) . 0
main = 0
