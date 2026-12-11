% case: O30-ineligible
% Rejected for `@gpu all`: a constructor in the head makes the predicate not function-free,
% and the reason says so.
% expect: reject
% reason: the pattern `pair(x,y)` of its head is not function-free
data node = a | b | c
ext out : ch(set(pair(node, node)))
table edge : −node × −node rows (a, b), (a, c), (b, c)
pred step : −pair(node, node)
step(pair(x, y)) :- edge(x, y) . 0
main = (∃s:set(pair(node, node))) (∃p:pair(node, node)) (s = @gpu all(p : step(p))) . out⟨s⟩ . 0
