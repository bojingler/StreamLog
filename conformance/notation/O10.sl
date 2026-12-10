% case: O10
% A condition of several atoms is a call of a generated predicate: a variable ground before
% it is an input, any other an output, and *then* sees the binding of the first answer.
% expands-to: O10.core.sl
% events: out!5 out!7 ✓
table edge : −int × −int rows (1, 2), (1, 5), (2, 7), (5, 3)
ext out : ch(int)
main = (∃x:int) (∃y:int) (∃z:int) (x = 1) .
  if edge(x, y) . y > 3 then out⟨y⟩ . if edge(y, z) . z > 10 then out⟨z⟩ . 0 else out⟨7⟩ . 0 else out⟨0⟩ . 0
