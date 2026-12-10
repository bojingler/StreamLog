% case: O13
% Rejected: an operand that is not ground where the calls of its expression stand. The
% message names the expression, not the generated call.
% expect: reject
% reason: the expression `y + 1` needs its operands ground
pred p : +int × −int
p(x, z) :- (z = x) . 0
pred r : +int × −int
r(x, z) :- (∃y:int) p(y + 1, z) . (y = x) . 0
main = 0
