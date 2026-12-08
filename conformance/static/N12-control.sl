% case: N12-control
% source: specification §2.6
% expect: accept
proc make : −int
make(y) :- (y = 7) . 0
main = make(7) . 0
