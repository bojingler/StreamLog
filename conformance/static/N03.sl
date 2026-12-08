% case: N03
% source: specification §2.6
% expect: reject
% reason: not a write capability
proc r' : prom(int) × +fut(int)
r'(u, f) :- wait f(u) . (u := 0) . 0
main = 0
