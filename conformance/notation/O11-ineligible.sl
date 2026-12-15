% case: O11-ineligible
% Rejected: the generated predicate of this query needs `x` as an input, since nothing in
% the query binds it, and an input that is not a relation `+set(ρ)` makes a predicate
% ineligible (§3.6 of v0.12); the message names the query it stands for. Until 0.2.22 this
% case divided by the constant 2, which v0.12 allows outside recursion.
% expect: reject
% reason: is not GPU-eligible
table edge : −int × −int rows (1, 2), (1, 5), (2, 7), (5, 3)
ext out : ch(set(int))
main = (∃u:set(int)) (∃x:int) (∃y:int) (x = 2) . (u = @gpu all(y : edge(1, y) . y div x > 1)) . out⟨u⟩ . 0
