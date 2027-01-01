% unit: 3.3:012
% R39 of §4.5: the receive end lies in a future that nobody can reach. Both are allowed.
ext out : ch(int)
% events: err(closed) ✓
% events: out!0 ✓
main = (νc:int, 1) (νψ:rcv(int)) (ψ! := c⁻) . c⁺⟨1⟩ . out⟨0⟩ . 0
