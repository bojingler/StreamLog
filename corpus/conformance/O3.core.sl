% The expansion of O3.
ext out : ch(int)
proc show : +int
show(n) :- out⟨n⟩ . 0
main = (∃x:int) (x = 4) . (∃t1:int) once int::add(x, 1, t1) . show(t1) . (∃t2:int) once int::add(x, 2, t2) . spawn show(t2) . 0
