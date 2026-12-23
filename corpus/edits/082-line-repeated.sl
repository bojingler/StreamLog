% case: O2
% An expression in a pure goal: its calls stand directly before the atom that contains it,
% an equation, a call or a comparison.
% expands-to: O2.core.sl
% events: out!10 out!0 ✓
ext out : ch(int)
pred step : +int × −int
step(x, y) :- (y = x * 2 + 4) . 0
step(x, y) :- (y = x * 2 + 4) . 0
pred twice : +int × −int
twice(x, y) :- step(x - 1, y) . 0
pred small : +int
small(x) :- x + 1 < 10 . 0
main = (∃y:int) once twice(4, y) . out⟨y⟩ . if small(y) then out⟨1⟩ . 0 else out⟨0⟩ . 0
