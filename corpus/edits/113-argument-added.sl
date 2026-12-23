% The expansion of O14.
table edge : −int × −int rows (1, 2), (1, 5)
pred main_if1 : +set(option(list(int))) × −int
main_if1(_, x) :- (x = 0) . 0
ext out : ch(int)
pred main_if1_1 : +int × −int
main_if1_1(x, y) :- edge(x, y) . ord::lt(3, y) . 0
main = (∃x:int) (∃y:int) (x = 1) . if main_if1_1(x, y) then out⟨y⟩ . 0 else out⟨0⟩ . 0
