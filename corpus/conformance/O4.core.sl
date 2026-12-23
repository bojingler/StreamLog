% The expansion of O4.
ext which : ch(int)
ext out : ch(int)
pred main_if1 : +int × +int
main_if1(x, y) :- (∃t:int) int::div(x, y, t) . ord::lt(0, t) . 0
main = (∃x:int) (∃y:int) (x = 7) . (y = 0) . if main_if1(x, y) then which⟨1⟩ . 0 else which⟨2⟩ . (∃t:int) once int::div(x, y, t) . out⟨t⟩ . 0
