% case: O18-unbound
% Rejected: `==` with an unbound operand; a comparison binds nothing.
% expect: reject
% reason: a comparison tests two values and binds nothing
ext out : ch(int)
main = (∃x:int) (∃y:int) (x = 3) . if x == y then out⟨y⟩ . 0 else out⟨0⟩ . 0
