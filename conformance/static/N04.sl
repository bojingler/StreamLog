% case: N04
% source: specification §2.6
% expect: reject
% reason: linear
proc d : prom(int) × +int
d(u, u) :- (u := 0) . 0
main = 0
