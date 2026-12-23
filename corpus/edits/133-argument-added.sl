% The expansion of O16.
ext out : ch(int)
proc same : +⋄α × +⋄α × +int
same(x, y, n) :- if ord::eq(x, y) then out⟨n⟩ . 0 else if same_if1({some([1]), none}, x, y, n) then (∃t:int) once int::sub(0, n, t) . out⟨t⟩ . 0 else out⟨0⟩ . 0
pred same_if1 : +set(option(list(int))) × +⋄α × +⋄α × +int
same_if1(_, x, y, n) :- ord::ne(x, y) . ord::lt(0, n) . 0
main = same(1, 1, 5) . same("a", "b", 3) . 0
