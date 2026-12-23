% case: O16
% Inside a clause with a type parameter: `x == y` at `⋄α` stays one test, `ord::eq`; a
% condition at `⋄α` and at `int` generates a predicate with the type parameter.
% expands-to: O16.core.sl
% events: out!5 out!-3 ✓
ext out : ch(int)
proc same : +⋄α × +⋄α × +int
same(x, y, n) :- if x == y then out⟨n⟩ . 0 else if x \== y . n > 0 then out⟨-n⟩ . 0 else out⟨0⟩ . 0
main = same(1, 1, 5) . same("out", "b", 3) . 0
