% case: O11
% An all query of several atoms. Its generated predicate is all-output and function-free,
% so `@gpu all` may use it (§3.6).
% expands-to: O11.core.sl
% events: out!{5} out!{5} ✓
table edge : −int × −int rows (1, 2), (1, 5), (2, 7), (5, 3)
ext out : ch(set(int))
main = (∃s:set(int)) (∃u:set(int)) (∃x:int) (∃y:int) (x = 1) .
  (s = all(y : edge(x, y) . y > 3)) . out⟨s⟩ .
  (u = @gpu all(y : edge(x, y) . y > 3)) . out⟨u⟩ . 0
