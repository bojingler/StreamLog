% case: O33-guard
% Rejected: the last clause has a guard. The clauses before it leave values for it, and a
% clause with a guard covers nothing, so some call would find no clause.
% expect: reject
% reason: do not cover every value
proc q : +int
q(0) :- 0
q(n) :- n > 0 | 0
main = q(0) . 0
