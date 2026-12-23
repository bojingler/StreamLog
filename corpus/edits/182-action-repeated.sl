% The expansion of O21.
data box = f(int)
ext out : ch(int)
ext outb : ch(box)
ext outl : ch(list(int))
ext outs : ch(set(int))
main = (∃x:int) (νφ:int) (x = 5) . (∃t1:int) once int::sub(x, 3, t1) . (∃t1:int) once int::sub(x, 3, t1) . out⟨t1⟩ . (∃t2:int) once int::sub(x, 3, t2) . out⟨t2⟩ .
  (∃t3:int) once int::sub(x, -3, t3) . out⟨t3⟩ . outb⟨f(-3)⟩ . outb⟨f(-3)⟩ . (∃t4:int) once int::sub(0, x, t4) . out⟨t4⟩ .
  outl⟨cons(1, cons(-2, nil))⟩ . outs⟨{-1, 2}⟩ . out⟨-1⟩ . (φ! := -1) . wait φ(v) . out⟨v⟩ . 0
