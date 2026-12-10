% case: O8-ratio
% Rejected: `x / 3/4`, which would read as `x / (3/4)` against left associativity.
% expect: reject
% reason: would read as `x / (3/4)`
ext outq : ch(rat)
main = (∃x:rat) (x = 1/2) . outq⟨x / 3/4⟩ . 0
