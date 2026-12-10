% case: O18
% `=` against `==`. In a condition `y = x` binds `y`; `x == 3` tests; `x = 4` with `x`
% ground is a test as well, and fails. `=` also links a variable to a channel.
% expands-to: O18.core.sl
% events: out!3 out!1 out!2 out!5 ✓
ext out : ch(int)
main = (∃x:int) (∃y:int) (∃k:ch(int)) (x = 3) . (k = out) .
  if y = x then out⟨y⟩ . if x == 3 then out⟨1⟩ . if x = 4 then out⟨9⟩ . 0 else out⟨2⟩ . k⟨5⟩ . 0 else out⟨0⟩ . 0 else out⟨0⟩ . 0
