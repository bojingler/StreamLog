% The expansion of O41: the predicate generated for the condition has one input, which it
% does not use, and is called with 0.
ext out : ch(int)
pred main_if1 : +int
main_if1(t) :- (∃t_0:int) int::div(1, 0, t_0) . ord::lt(0, t_0) . 0
main = if main_if1(0) then out⟨1⟩ . 0 else out⟨0⟩ . 0
