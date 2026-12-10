% case: O17-tabled
% Rejected: under `tabled all` the predicate generated for `p(x div y, z)` calls `int::div`,
% and it is not eligible (§3.6); the message says why and which query it stands for.
% expect: reject
% reason: is not GPU-eligible
pred p : +int × −int
p(x, z) :- (z = x) . 0
main = (∃x:int) (∃y:int) (∃z:int) (∃s:set(int)) (x = 7) . (y = 0) . (s = tabled all(z : p(x div y, z))) . 0
