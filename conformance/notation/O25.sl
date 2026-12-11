% case: O25
% Patterns in the heads of pure clauses. The equations of the patterns stand at the front of
% the body, those of the `+` positions first; an output pattern whose variables the inputs
% do not ground is written once more at the end. Clauses keep their order, and so do the
% answers: `elem` gives 7 before 8.
% expands-to: O25.core.sl
% events: out!3 lists!cons(1,cons(2,cons(3,nil))) out!7 ✓
ext out : ch(int)
ext lists : ch(list(int))
pred len : +list(int) × −int
len([], 0) :- 0
len([_ | t], n) :- (∃m:int) len(t, m) . (n = m + 1) . 0
pred app : +list(int) × +list(int) × −list(int)
app([], m, m) :- 0
app([h | t], m, [h | u]) :- app(t, m, u) . 0
pred elem : −int × +list(int)
elem(x, [x | _]) :- 0
elem(x, [_ | t]) :- elem(x, t) . 0
main = (∃n:int) once len([4, 5, 6], n) . out⟨n⟩ . (∃r:list(int)) once app([1, 2], [3], r) . lists⟨r⟩ . (∃x:int) once elem(x, [7, 8]) . out⟨x⟩ . 0
