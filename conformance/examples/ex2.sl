% Example 2 (specification §3.9): search and bulk queries.
% events: report!{b,c,d} ✓
data node = a | b | c | d
Ext: report : ch(set(node))

table edge : −node × −node          rows (a,b), (b,c), (c,d)
pred  path : −node × −node
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0

P₀ = (∃s:set(node)) (∃y:node) (s = @gpu all(y : path(a, y))) . report⟨s⟩ . 0
