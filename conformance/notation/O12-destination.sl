% case: O12-destination
% Rejected: an expression in the destination of an all form.
% expect: reject
% reason: in the destination of an all form
table edge : −int × −int rows (1, 2)
main = (∃n:int) (∃z:int) (n + 1 = all(z : edge(1, z))) . 0
