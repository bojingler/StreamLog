% case: N14
% source: specification §2.6
% expect: reject
% reason: no instance
proc q : +ch(int) × +ch(int)
q(c, d) :- if ord::lt(c, d) then 0 else 0
main = 0
