% case: O34
% Rejected: a clause that can never apply. In the formal syntax an identifier in a head is a
% constant only if one of that spelling is declared, so the misspelt `png` is a variable
% that takes every value; the message names the clause that takes them, and why.
% expect: reject
% reason: clause 2 of `q` can never apply: clause 1 takes every value it matches; `png` in clause 1 is a variable
data msg = ping | stop
proc q : +msg
q(png) :- 0
q(stop) :- 0
main = q(stop) . 0
