% The expansion of O7.
ext out : ch(int)
main = (∃x:int) (x = 2) .
  (∃t1:int) (∃t2:int) once int::sub(1, 2, t1) . once int::sub(t1, 3, t2) . out⟨t2⟩ .
  (∃t3:int) (∃t4:int) once int::mul(3, 4, t3) . once int::add(2, t3, t4) . out⟨t4⟩ .
  (∃t5:int) once int::mul(-2, 3, t5) . out⟨t5⟩ .
  (∃t6:int) (∃t7:int) once int::sub(0, x, t6) . once int::mul(t6, 3, t7) . out⟨t7⟩ .
  (∃t8:int) (∃t9:int) once int::add(2, 3, t8) . once int::mul(t8, 4, t9) . out⟨t9⟩ . 0
