% case: O22
% Rejected: an expression in a clause head, which has variables only.
% expect: reject
% reason: a clause head has variables only
pred p : +int × −int
p(x + 1, y) :- (y = x) . 0
main = 0
