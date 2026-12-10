% The expansion of O10.
table edge : −int × −int rows (1, 2), (1, 5), (2, 7), (5, 3)
ext out : ch(int)
pred main_if1 : +int × −int
main_if1(x, y) :- edge(x, y) . ord::lt(3, y) . 0
pred main_if2 : +int × −int
main_if2(y, z) :- edge(y, z) . ord::lt(10, z) . 0
main = (∃x:int) (∃y:int) (∃z:int) (x = 1) .
  if main_if1(x, y) then out⟨y⟩ . if main_if2(y, z) then out⟨z⟩ . 0 else out⟨7⟩ . 0 else out⟨0⟩ . 0
