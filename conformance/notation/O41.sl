% case: O41
% A condition without variables that still needs a predicate of its own (a `div`, which has
% no answer for some values, stays in the condition) gets an input it does not use, called
% with 0, since a predicate has at least one parameter (§1.6). With no answer, the
% else-branch runs. Found by the generated programs with notation (0.1.19).
% expands-to: O41.core.sl
% events: out!0 ✓
ext out : ch(int)
main = if 1 div 0 > 0 then out⟨1⟩ . 0 else out⟨0⟩ . 0
