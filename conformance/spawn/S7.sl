% case: S7 (specification §5.2), over fixtures/bulk.sl; once for each OP in {all, tabled all, @gpu all}.
% script: err(fail) err(poisoned(fail)) ✓ inspect(φ) = Err(fail)
proc worker : prom(set(node))
worker(u) :-
  (∃s:set(node)) (∃y:node)
    (s = OP(y : path(a, y))) .
    (s = OP(y : path(b, y))) .
    (u := s) . 0

main = (νφ:set(node)) spawn worker(φ!) . wait φ(r) . report⟨r⟩ . 0
