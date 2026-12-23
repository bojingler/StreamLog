% events: out!{b,c} ✓
data node = a | b | c
Ext: out : ch(set(node))
table edge : −node × −node rows (a,b), (b,c)
pred path : −node × −node
path(x, y) :- (∃z:node) path(x, z) . edge(z, y) . 0
path(x, y) :- edge(x, y) . 0
P₀ = (∃s:set(node)) (∃y:node) (s = tabled all(y : path(a, y))) . out⟨s⟩ . 0
