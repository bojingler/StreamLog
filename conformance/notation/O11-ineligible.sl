% case: O11-ineligible
% Rejected: the generated predicate of this query calls `int::div`, a built-in with an
% output, so `@gpu all` cannot use it; the message names the query it stands for.
% expect: reject
% reason: is not GPU-eligible
table edge : −int × −int rows (1, 2), (1, 5), (2, 7), (5, 3)
ext out : ch(set(int))
main = (∃u:set(int)) (∃x:int) (∃y:int) (x = 1) . (u = @gpu all(y : edge(x, y) . y div 2 > 1)) . out⟨u⟩ . 0
