% case: O34-value
% Rejected: reachability compares values, not spellings. At `rat`, `2/2` is the value `1`,
% which the first clause takes.
% expect: reject
% reason: clause 2 of `q` can never apply: clause 1 takes every value it matches
proc q : +rat
q(1) :- 0
q(2/2) :- 0
q(_) :- 0
main = q(1/2) . 0
