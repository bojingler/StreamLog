% The expansion of O31: one clause, a chain of `if`s whose conditions are generated
% predicates; the last clause's equation is an action.
data shape = sq(int) | rect(int, int)
ext out : ch(int)
pred bigger : +int × +int × −int
bigger(x, y, z) :- ord::lt(y, x) . (∃t:int) int::sub(x, y, t) . (z = t) . 0
proc show : +shape
show(y1) :- (∃n:int) if show_if1(y1, n) then out⟨n⟩ . 0 else (∃w:int) (∃h:int) (∃d:int) if show_if2(y1, w, h, d) then out⟨d⟩ . 0 else (∃n_8:int) if show_if3(y1, n_8) then (∃t:int) once int::sub(0, n_8, t) . out⟨t⟩ . 0 else (∃_9:int) (∃_10:int) (y1 = rect(_9,_10)) . out⟨0⟩ . 0
pred show_if1 : +shape × −int
show_if1(y1, n) :- (y1 = sq(n)) . ord::lt(10, n) . 0
pred show_if2 : +shape × −int × −int × −int
show_if2(y1, w, h, d) :- (y1 = rect(w,h)) . bigger(w, h, d) . 0
pred show_if3 : +shape × −int
show_if3(y1, n) :- (y1 = sq(n)) . 0
main = show(sq(12)) . show(sq(3)) . show(rect(5,2)) . show(rect(2,5)) . 0
