% case: O37
% Rejected: clauses of one procedure that do not stand together. Their order is their
% meaning, so they stand one after another.
% expect: reject
% reason: the clauses of `q` do not stand together
proc q : +int
q(0) :- 0
proc r : +int
r(_) :- 0
q(_) :- 0
main = q(0) . 0
