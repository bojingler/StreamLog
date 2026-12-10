% case: O12-set
% Rejected: an expression in a set value.
% expect: reject
% reason: in a set value
ext outs : ch(set(int))
main = (∃n:int) (n = 1) . outs⟨{n + 1}⟩ . 0
