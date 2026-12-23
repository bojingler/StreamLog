% case: O14
% A generated name that the program already uses gets a suffix.
% expands-to: O14.core.sl
% events: out!5 ✓
table edge : −int × −int rows (1, 2), (1, 5)
pred main_if1 : −int
main_if1(x) :- (x = 0) . 0
ext out : ch(int)
main = (∃x:int) (∃y:int) (x = 1) . if edge(x, y) . y > 3 then out⟨y⟩ . 0 else out⟨0⟩ . 0
