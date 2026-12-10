% case: O12-template
% Rejected: an expression in the template of an all form.
% expect: reject
% reason: in the template of an all form
table edge : −int × −int rows (1, 2)
main = (∃s:set(int)) (∃z:int) (s = all(z + 1 : edge(1, z))) . 0
