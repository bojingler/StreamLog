% case: C7 (not from the specification), over fixtures/contract.sl.
% R-PAR, R-ERROR: a failing component poisons only what it owns. Here it is the last component.
% script: err(fail) quiescent in(go, 4) out!4 ✓
main = (νφ:int) ( go(g) . (φ! := g) . 0 | ( wait φ(x) . out⟨x⟩ . 0 | (1 = 2) . 0 ) )
