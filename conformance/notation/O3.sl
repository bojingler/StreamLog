% case: O3
% An expression in an argument of a procedure call and of a spawn: its calls go into
% `once`s before the action.
% expands-to: O3.core.sl
% events: out!5 out!6 ✓
ext out : ch(int)
proc show : +int
show(n) :- out⟨n⟩ . 0
main = (∃x:int) (x = 4) . show(x + 1) . spawn show(x + 2) . 0
