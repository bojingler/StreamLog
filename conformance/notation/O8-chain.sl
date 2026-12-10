% case: O8-chain
% Rejected: comparisons do not chain.
% expect: reject
% reason: comparisons do not chain
ext out : ch(int)
main = (∃n:int) (n = 1) . if 0 < n < 2 then out⟨1⟩ . 0 else out⟨0⟩ . 0
