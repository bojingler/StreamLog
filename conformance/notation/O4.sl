% case: O4
% Placement. In a condition `x div y` stays in the query, so with `y = 0` the condition has
% no answer and *else* runs. In a send it goes into a `once` before the send, and the task
% fails, as the send itself would.
% expands-to: O4.core.sl
% events: which!2 err(fail) ✓
ext which : ch(int)
ext out : ch(int)
main = (∃x:int) (∃y:int) (x = 7) . (y = 0) . if x div y > 0 then which⟨1⟩ . 0 else which⟨2⟩ . out⟨x div y⟩ . 0
