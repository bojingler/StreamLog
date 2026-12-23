% The expansion of O19.
table item : −int rows (1), (2), (3)
ext out : ch(int)
pred main_if1 : −int
main_if1(x) :- item(x) . ord::lt(1, x) . 0
pred main_if2 : −int
main_if2(y) :- item(y) . ord::lt(9223372036854775807, y) . 0
main = (∃x:int) (∃y:int) if main_if1(x) then out⟨x⟩ . if main_if2(y) then out⟨y⟩ . 0 else out⟨0⟩ . 0 else out⟨-1⟩ . 0
