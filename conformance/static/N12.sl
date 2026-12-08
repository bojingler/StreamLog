% case: N12
% source: specification §2.6
% expect: reject
% reason: cannot be spawned
proc make : −int
make(y) :- (y = 7) . 0
main = spawn make(7) . 0
