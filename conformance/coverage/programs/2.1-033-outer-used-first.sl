% unit: 2.1:033
ext out : ch(int)
% events: out!2 ✓
main = (νφ:int) φ! := 1 . (νφ:int) φ! := 2 . wait φ(x) . out⟨x⟩ . 0
