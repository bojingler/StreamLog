% case: O6-slash
% Rejected: `/` on `int`. It divides rationals only; integers are divided by `div`.
% expect: reject
% reason: `/` divides rationals
ext out : ch(int)
main = (∃n:int) (∃m:int) (n = 7) . (m = 2) . out⟨n / m⟩ . 0
