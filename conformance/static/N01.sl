% case: N01
% source: specification §2.6
% expect: reject
% reason: not a write capability
proc q : prom(int)
q(u) :- (∃u:int) (u := 0) . 0
main = 0
