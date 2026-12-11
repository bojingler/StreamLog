% case: O29
% Rejected: an operator inside a pattern, as in O22: the calls of an expression have no place
% in a head.
% expect: reject
% reason: a pattern has no operators
pred p : +list(int) × −int
p([x + 1 | _], x) :- 0
main = 0
