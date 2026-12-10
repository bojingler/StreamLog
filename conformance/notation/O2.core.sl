% The expansion of O2.
ext out : ch(int)
pred step : +int × −int
step(x, y) :- (∃t1:int) (∃t2:int) int::mul(x, 2, t1) . int::add(t1, 4, t2) . (y = t2) . 0
pred twice : +int × −int
twice(x, y) :- (∃t:int) int::sub(x, 1, t) . step(t, y) . 0
pred small : +int
small(x) :- (∃t:int) int::add(x, 1, t) . ord::lt(t, 10) . 0
main = (∃y:int) once twice(4, y) . out⟨y⟩ . if small(y) then out⟨1⟩ . 0 else out⟨0⟩ . 0
