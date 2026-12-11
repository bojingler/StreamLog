% case: O22
% Rejected: an expression in a clause head. A head has patterns, and a pattern has no operators.
% expect: reject
% reason: a pattern has no operators
pred p : +int × −int
p(x + 1, y) :- (y = x) . 0
main = 0
