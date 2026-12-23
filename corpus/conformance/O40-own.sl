% case: O40-own
% A program that includes `listkit` and declares an `append` of its own: the names of the
% library are qualified, so they do not clash with the program's.
% events: out!cons(3,cons(1,cons(2,nil))) out!cons(1,cons(2,cons(3,nil))) ✓
include listkit
ext out : ch(list(int))
pred append : +list(int) × +int × −list(int)
append(l, x, [x | l]) :- 0
main = (∃a:list(int)) (∃b:list(int)) once append([1, 2], 3, a) . out⟨a⟩ . once listkit::append([1, 2], [3], b) . out⟨b⟩ . 0
