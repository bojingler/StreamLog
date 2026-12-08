% case: G12 (specification §5.1), over fixtures/bulk.sl; once for each OP.
% Routing between two tasks with one query each. Batch-shape set: {(L,1), (R,1)}.
% Each script is also run with the two commits swapped (the primed scripts).
% batch-shape: {(L,1), (R,1)}
% labels: L R
% script σ_L: release(L) reach(L,1) release(R) reach(R,1) commit(L,1) commit(R,1) release(L) release(R)
% events σ_L: report!{b,c,d} report2!{d} ✓
% script σ_R: release(L) reach(L,1) release(R) reach(R,1) commit(L,1) commit(R,1) release(R) release(L)
% events σ_R: report2!{d} report!{b,c,d} ✓
% script σ_L': release(L) reach(L,1) release(R) reach(R,1) commit(R,1) commit(L,1) release(L) release(R)
% events σ_L': report!{b,c,d} report2!{d} ✓
% script σ_R': release(L) reach(L,1) release(R) reach(R,1) commit(R,1) commit(L,1) release(R) release(L)
% events σ_R': report2!{d} report!{b,c,d} ✓
main =   (∃s:set(node)) (∃y:node) (s = OP(y : path(a, y))) . report⟨s⟩ . 0
       | (∃s:set(node)) (∃y:node) (s = OP(y : path(c, y))) . report2⟨s⟩ . 0
