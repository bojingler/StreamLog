% case: P15-unreachable-cap
% expect: reject
proc q : prom(int)
q(u) :- if ord::lt(2, 1) then 0 else (u := 1) . 0
main = 0
