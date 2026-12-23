% The expansion of O11.
table edge : −int × −int rows (1, 2), (1, 5), (2, 7), (5, 3)
ext out : ch(set(int))
pred main_all1 : +int × −int
main_all1(x, y) :- edge(x, y) . ord::lt(3, y) . 0
pred main_all2 : −int × −int
main_all2(x, y) :- edge(x, y) . ord::lt(3, y) . 0
main = (∃s:set(int)) (∃u:set(int)) (∃x:int) (∃y:int) (x = 1) .
  (s = all(y : main_all1(x, y))) . out⟨s⟩ .
  (u = @gpu all(y : main_all2(x, y))) . out⟨u⟩ . 0
