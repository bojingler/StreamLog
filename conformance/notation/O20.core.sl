% The expansion of O20.
table edge : −int × −int rows (1, 2), (1, 5), (2, 7), (5, 3)
pred path : −int × −int
path(x, y) :- edge(x, y) . 0
ext out : ch(set(int))
pred main_all1 : −int × −int
main_all1(x, y) :- path(x, y) . ord::lt(3, y) . 0
main = (∃x:int) (∃s:set(int)) (∃y:int) (x = 1) . (s = tabled all(y : main_all1(x, y))) . out⟨s⟩ . 0
