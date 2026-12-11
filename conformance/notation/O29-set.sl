% case: O29-set
% Rejected: a set pattern with a variable. A set is matched as a value; with variables it has
% no canonical order to match against.
% expect: reject
% reason: a set in a pattern is a value and has no variables
pred p : +set(int) × −int
p({1, x}, x) :- 0
main = 0
