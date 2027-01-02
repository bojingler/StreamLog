% unit: 1.3:006
% expect: reject
% reason: expected
% Nor is the position of a future.
ext out : ch(int)
main = (νφ:int) (φ! := 1) . wait (φ : fut(int))(x) . out⟨x⟩ . 0
