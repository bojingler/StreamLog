% case: O21-set
% Rejected: a negation in a set value, which holds values only.
% expect: reject
% reason: in a set value
ext outs : ch(set(int))
main = (∃x:int) (x = 1) . outs⟨{-x}⟩ . 0
