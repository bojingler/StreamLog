% case: N45
% source: specification §2.6
% expect: reject
% reason: uses `odd`, a member of its own recursive group, negatively
pred even : +int
pred odd : +int
even(n) :- ¬odd(n) . 0
odd(n) :- ¬even(n) . 0
main = 0
