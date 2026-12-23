% The expansion of O17.
table edge : −int × −int rows (1, 2), (1, 5), (2, 7), (5, 3)
pred p : +int × −int
p(x, z) :- (z = x) . 0
pred path : −int × −int
path(x, y) :- edge(x, y) . 0
ext out : ch(int)
ext set1 : ch(set(int))
pred main_all1 : +int × +int × −int
main_all1(x, y, z) :- (∃t:int) int::div(x, y, t) . p(t, z) . 0
pred main_all2 : −int × +int × +int × −int
main_all2(w, x, y, z) :- (∃t:int) int::div(x, y, t) . (w = t) . p(w, z) . 0
pred main_all3 : +int × −int
main_all3(x, z) :- (∃t1:int) (∃t2:int) int::div(x, 7, t1) . int::add(t1, 1, t2) . p(t2, z) . 0
pred main_all4 : −int × −int
main_all4(w, z) :- edge(1, w) . (∃t:int) int::add(w, 1, t) . p(t, z) . 0
pred main_if1 : +int × +int × −int
main_if1(x, y, z) :- (∃t:int) int::div(x, y, t) . p(t, z) . 0
main = (∃x:int) (∃y:int) (∃w:int) (∃z:int) (∃s1:set(int)) (∃s2:set(int)) (∃s3:set(int)) (∃s4:set(int)) (∃s5:set(int)) (x = 7) . (y = 0) .
  (s1 = all(z : main_all1(x, y, z))) . set1⟨s1⟩ .
  (s2 = all(z : main_all2(w, x, y, z))) . set1⟨s2⟩ .
  (∃t:int) once int::sub(x, 6, t) . (s3 = tabled all(z : path(t, z))) . set1⟨s3⟩ .
  (s4 = all(z : main_all3(x, z))) . set1⟨s4⟩ .
  (s5 = all(z : main_all4(w, z))) . set1⟨s5⟩ .
  if main_if1(x, y, z) then out⟨1⟩ . 0 else out⟨2⟩ . 0
