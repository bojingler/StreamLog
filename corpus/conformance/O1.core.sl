% The expansion of O1.
ext out : ch(int)
main = (∃x:int) (x = 3) . (∃t1:int) (∃t2:int) once int::mul(x, 2, t1) . once int::add(t1, 1, t2) . out⟨t2⟩ . 0
