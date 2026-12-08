% case: N02
% source: specification §2.6
% expect: reject
% reason: not a write capability
proc r : prom(int) × +ch(int)
r(u, c) :- c(u) . (u := 0) . 0
main = 0
