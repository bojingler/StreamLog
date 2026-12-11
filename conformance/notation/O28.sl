% case: O28
% Rejected: an output pattern with a variable that the body never grounds. The message names
% the pattern of the head as written, not the parameter that stands for it.
% expect: reject
% reason: the output pattern `pair(x,z)` leaves `z` unbound
pred p : +int × −pair(int, int)
p(x, pair(x, z)) :- x > 0 . 0
main = 0
