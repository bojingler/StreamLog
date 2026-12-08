% case: G10 (specification §5.1), over fixtures/bulk.sl; once for each OP.
% The mismatch with an owned future. The default script is used.
% labels: W Q
% before-outcome: inspect(φ) = Err(fail)
% events: err(fail) err(poisoned(fail)) ✓
main = (νφ:set(node)) ( wait φ(r) . report⟨r⟩ . 0
                      | (∃s:set(node)) (∃y:node)
                          (s = OP(y : path(a, y))) . (s = OP(y : path(b, y))) . (φ! := s) . 0 )
