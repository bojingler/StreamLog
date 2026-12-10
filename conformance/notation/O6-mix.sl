% case: O6-mix
% Rejected: an operator with an `int` and a `rat` operand. The message names the conversion.
% expect: reject
% reason: mixes int and rat
ext outq : ch(rat)
main = (∃n:int) (∃q:rat) (n = 1) . (q = 1/2) . outq⟨n + q⟩ . 0
