% case: O24
% Rejected, with its own message: `if x = y` with both sides unbound grounds neither, and a
% condition, like every query, leaves the variables it binds ground.
% expect: reject
% reason: binds neither `x` nor `y` to a value
ext out : ch(int)
main = (∃x:int) (∃y:int) if x = y then out⟨1⟩ . 0 else out⟨0⟩ . 0
