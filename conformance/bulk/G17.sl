% case: G17 (specification §5.1), over fixtures/bulk.sl; once for each OP.
% One failing and one succeeding request that are pending together. Batch-shape set: {(F,2), (G,1)}.
% Both scripts end with the inspections of φ and ψ before the outcome.
% batch-shape: {(F,2), (G,1)}
% labels: W1 W2 F G
% script σ_F: release(W1) suspended(W1) release(W2) suspended(W2) release(F) reach(F,1) release(G) reach(G,1) commit(F,1) reach(F,2) commit(F,2) woken(W1) inspect(φ) = Err(fail) inspect(ψ) = None release(W1) commit(G,1) release(G) woken(W2) release(W2) inspect(φ) = Err(fail) inspect(ψ) = Some({d})
% events σ_F: err(fail) err(poisoned(fail)) report2!{d} ✓
% script σ_G: release(W1) suspended(W1) release(W2) suspended(W2) release(F) reach(F,1) release(G) reach(G,1) commit(F,1) reach(F,2) commit(G,1) inspect(φ) = None inspect(ψ) = None release(G) woken(W2) release(W2) commit(F,2) woken(W1) release(W1) inspect(φ) = Err(fail) inspect(ψ) = Some({d})
% events σ_G: report2!{d} err(fail) err(poisoned(fail)) ✓
main = (νφ:set(node)) (νψ:set(node))
       (   wait φ(r) . report⟨r⟩ . 0
         | wait ψ(r) . report2⟨r⟩ . 0
         | (∃s:set(node)) (∃y:node)
             (s = OP(y : path(a, y))) . (s = OP(y : path(b, y))) . (φ! := s) . 0
         | (∃s:set(node)) (∃y:node) (s = OP(y : path(c, y))) . (ψ! := s) . 0 )
