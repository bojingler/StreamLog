% The expansion of O5.
ext outi : ch(int)
ext outq : ch(rat)
main = (∃n:int) (∃q:rat) (n = 3) . (q = 3/2) . (∃t1:int) once int::add(n, 1, t1) . outi⟨t1⟩ . (∃t2:rat) once rat::add(q, 1, t2) . outq⟨t2⟩ . (∃t3:rat) once rat::div(1, 2, t3) . outq⟨t3⟩ . (∃t4:int) once int::add(1, 2, t4) . (∃t4:int) once int::add(1, 2, t4) . outi⟨t4⟩ . 0
