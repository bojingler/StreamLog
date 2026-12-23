% case: O31
% A clause set: the first clause in textual order whose patterns match and whose guard has an
% answer is taken, and the guard's bindings reach the body (`d` here). The guard of the
% formal syntax binds its variables with `(∃x:τ)` before it.
% expands-to: O31.core.sl
% events: out!12 out!-3 out!3 out!0 ✓
data shape = sq(int) | rect(int, int)
ext out : ch(int)
pred bigger : +int × +int × −int
bigger(x, y, z) :- x > y . (z = x - y) . 0
proc show : +shape
show(sq(n)) :- n > 10 | out⟨n⟩ . 0
show(rect(w, h)) :- (∃d:int) bigger(w, h, d) | out⟨d⟩ . 0
show(sq(n)) :- out⟨-n⟩ . 0
show(rect(_, _)) :- out⟨0⟩ . 0
main = show(sq(12)) . show(sq(3)) . show(rect(5, 2)) . show(rect(2, 5)) . 0
