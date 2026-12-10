% case: O17-gpu
% Rejected: the same query under `@gpu all`.
% expect: reject
% reason: is not GPU-eligible
pred p : +int × −int
p(x, z) :- (z = x) . 0
main = (∃x:int) (∃y:int) (∃z:int) (∃s:set(int)) (x = 7) . (y = 0) . (s = @gpu all(z : p(x div y, z))) . 0
