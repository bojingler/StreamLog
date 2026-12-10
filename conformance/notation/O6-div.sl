% case: O6-div
% Rejected: `div` on `rat`.
% expect: reject
% reason: `div` works on int
ext outq : ch(rat)
main = (∃q:rat) (q = 1/2) . outq⟨q div 2⟩ . 0
