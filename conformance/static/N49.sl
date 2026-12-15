% case: N49
% source: specification §2.6
% expect: reject
% reason: in the aggregate
pred small : −int
small(n) :- (n = count{y:int | ord::lt(y, 3)}) . 0
main = 0
