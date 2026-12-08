% case: C8 (not from the specification), over fixtures/contract.sl.
% R-PAR, R-ERROR: a failing component poisons only what it owns. Here it is the first component.
% script: err(fail) quiescent in(go, 4) out!4 ✓
main = (νφ:int) ( (1 = 2) . 0 | ( wait φ(x) . out⟨x⟩ . 0 | go(g) . (φ! := g) . 0 ) )
