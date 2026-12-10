% case: O19
% A condition with outputs: *then* sees the first answer in search order (the rows of a
% table ascend in the canonical order); with no answer, *else* runs.
% expands-to: O19.core.sl
% events: out!2 out!0 ✓
table item : −int rows (3), (1), (2)
ext out : ch(int)
main = (∃x:int) (∃y:int) if item(x) . x > 1 then out⟨x⟩ . if item(y) . y > 5 then out⟨y⟩ . 0 else out⟨0⟩ . 0 else out⟨-1⟩ . 0
