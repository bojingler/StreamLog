% case: G32 (specification §5.1, v0.12), over fixtures/bulk.sl and fixtures/bulk-v012.sl; for tabled all and @gpu all.
% Two tasks ask the same predicate at two different relations, with the scripts of G12. Batch-shape set: {(L,1), (R,1)}.
% Each script is also run with the two commits swapped (the primed scripts).
% batch-shape: {(L,1), (R,1)}
% labels: L R
% script σ_L: release(L) reach(L,1) release(R) reach(R,1) commit(L,1) commit(R,1) release(L) release(R)
% events σ_L: report!{b,c} report2!{a,b} ✓
% script σ_R: release(L) reach(L,1) release(R) reach(R,1) commit(L,1) commit(R,1) release(R) release(L)
% events σ_R: report2!{a,b} report!{b,c} ✓
% script σ_L': release(L) reach(L,1) release(R) reach(R,1) commit(R,1) commit(L,1) release(L) release(R)
% events σ_L': report!{b,c} report2!{a,b} ✓
% script σ_R': release(L) reach(L,1) release(R) reach(R,1) commit(R,1) commit(L,1) release(R) release(L)
% events σ_R': report2!{a,b} report!{b,c} ✓
main =   (∃s:set(node)) (∃y:node) (s = OP(y : hop({pair(a,b), pair(b,c)}, a, y))) . report⟨s⟩ . 0
       | (∃s:set(node)) (∃y:node) (s = OP(y : hop({pair(a,b), pair(b,a)}, a, y))) . report2⟨s⟩ . 0
