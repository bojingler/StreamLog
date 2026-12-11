% case: O35
% Rejected: a pattern at a promise parameter. A procedure's patterns stand at its `+` value
% parameters only; its promises and outputs are bound by its body.
% expect: reject
% reason: a pattern stands only at a `+` value parameter of a procedure
proc q : +int × prom(option(int))
q(0, some(x)) :- 0
q(_, r) :- (r := none) . 0
main = 0
