% Fixture of specification §5.1 (backend conformance).
data node  = a | b | c | d
data boxed = box(node)
data arg   = wrap(set(node)) | plain
Ext: report : ch(set(node)),  report2 : ch(set(node)),  reportb : ch(set(boxed)),  reportp : ch(set(pair(node, node))),
     reports : ch(set(string))

table edge : −node × −node          rows (a,b), (a,c), (b,c), (c,d)
table rel  : −node × −node          rows (a,a), (a,b), (b,b), (c,d)
table cyc  : −node × −node          rows (a,b), (b,a)
table tag  : −arg                   row  (plain)
% The rows of `word` are written and loaded in the order "Z", "a", "B".
table word : −string                rows ("Z"), ("a"), ("B")

pred path : −node × −node
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0

pred reach : −node × −node
reach(x, y) :- cyc(x, y) . 0
reach(x, y) :- (∃z:node) cyc(x, z) . reach(z, y) . 0

pred nos : +set(pair(int, list(int))) × −set(node)

pred copy : +set(node) × −set(node)
copy(i, o) :- (o = i) . 0

pred up : −node × −node
up(x, y) :- cyc(x, y) . ord::lt(x, y) . 0

pred early : −string
early(w) :- word(w) . ord::lt(w, "a") . 0

% case: G17 (specification §5.1), over fixtures/bulk.sl; once for each @gpu all.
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
             (s = @gpu all(y : path(a, y))) . (s = @gpu all(y : path(b, y))) . (φ! := s) . 0
         | (∃s:set(node)) (∃y:node) (s = @gpu all(y : path(c, y))) . (ψ! := s) . 0 )
