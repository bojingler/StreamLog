% case: O27
% A variable repeated across positions is a test of equality; each `_` is a variable of its
% own, so `[_, x | _]` takes the second element. Literals in heads: a rational, a string and
% a negative integer, compared by value: at `rat`, `2/2` is `1`.
% events: out!1 out!0 out!20 out!-1 out!1 out!-2 ✓
ext out : ch(int)
pred same : +int × +int × −int
same(x, x, 1) :- 0
same(_, _, 0) :- 0
pred second : +list(set(int)) × +list(int) × −int
second(_, [_, x | _], x) :- 0
pred code : +rat × +string × −int
code(1/2, "half", -1) :- 0
code(1, _, 1) :- 0
code(_, "neg", -2) :- 0
main = (∃a:int) once same(3, 3, a) . out⟨a⟩ . (∃b:int) once same(3, 4, b) . out⟨b⟩ .
  (∃c:int) once second([{1}, {}, {1}], [10, 20, 30], c) . out⟨c⟩ .
  (∃d:int) once code(1/2, "half", d) . out⟨d⟩ . (∃e:int) once code(2/2, "x", e) . out⟨e⟩ .
  (∃f:int) once code(3/4, "neg", f) . out⟨f⟩ . 0
