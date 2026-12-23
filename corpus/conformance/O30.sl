% case: O30
% Eligibility. A constant in the head of an all-output predicate is an equation of constants,
% which §3.6 allows, so `from_a` stays GPU-eligible and runs on every device.
% events: out!{b,c} ✓
data node = a | b | c
ext out : ch(set(node))
table edge : −node × −node rows (a, b), (a, c), (b, c)
pred from_a : −node × −node
from_a(a, y) :- edge(a, y) . 0
main = (∃s:set(node)) (∃y:node) (s = @gpu all(y : from_a(a, y))) . out⟨s⟩ . 0
