% case: N42
% source: specification §2.6
% expect: reject
% reason: never bound or passed on
proc q : prom(α)
q(u) :- once ord::lt(0, 0) . 0
main = 0
