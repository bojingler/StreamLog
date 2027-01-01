% unit: 2.1:033
% expect: reject
% reason: the write capability `φ!` is never used
ext out : ch(int)
main = (νφ:int) (νφ:int) φ! := 1 . wait φ(x) . out⟨x⟩ . 0
