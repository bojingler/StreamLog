% The expansion of O15.
ext inl : ch(list(int))
ext outl : ch(list(int))
ext out : ch(int)
pred len : +list(α) × −int
len(l, n) :- (l = nil) . (n = 0) . 0
len(l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) len(t, m) . (∃s:int) int::add(m, 1, s) . (n = s) . 0
main = (∃l:list(int)) (∃n:int) (∃k:int) inl(l) . (∃s:int) once int::add(4, 5, s) . outl⟨cons(0, cons(s, l))⟩ . once len(l, n) . out⟨n⟩ .
  once len((nil : list(int)), k) . out⟨k⟩ . 0
