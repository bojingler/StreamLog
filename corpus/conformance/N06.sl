% case: N06
% source: specification §2.6
% expect: accept
proc ok : prom(int)
ok(u) :- (∃z:int) (z = 0) . (u := z) . 0
main = 0
