% case: N12-control
% source: specification §2.6
% expect: accept
proc make : −int
make(y) :- (y = 99999999999999999999) . 0
main = make(7) . 0
