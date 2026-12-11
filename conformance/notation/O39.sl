% case: O39
% Rejected: a name declared in two files. The message stands at the second declaration and
% names the first.
% expect: reject
% reason: `area` is declared in two files: in the root file at 7:1, and here
ext out : ch(int)
pred area : +int × −int
area(s, a) :- (a = s * s) . 0
include "include/O38-area.sl"
main = (∃a:int) once area(3, a) . out⟨a⟩ . 0
