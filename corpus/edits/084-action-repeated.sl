% events: stuck!{dot,eve} out!2 out!11 out!6 ✓
data node = ann | bob | cid | dot | eve
Ext: stuck : ch(set(node)), out : ch(int)

table edge : −node × −node rows (ann, bob), (ann, cid), (bob, cid), (cid, dot)
table cost : −node × −int rows (ann, 3), (bob, 1), (cid, 3), (dot, 2), (eve, 2)

pred moves : −node
moves(x) :- (∃y:node) edge(x, y) . 0
pred still : −node
still(x) :- (∃w:int) cost(x, w) . ¬moves(x) . 0
pred nstill : −int
nstill(n) :- (n = count{x:node | still(x)}) . 0
pred spend : −int
spend(s) :- (s = sum{w:int, x:node | cost(x, w)}) . 0
pred price : −int
price(w) :- (∃x:node) cost(x, w) . 0
pred prices : −int
prices(s) :- (s = sum{w:int | price(w)}) . 0

P₀ = (∃s:set(node)) (∃x:node) (s = tabled all(x : still(x))) . stuck⟨s⟩ . (∃a:int) once nstill(a) . out⟨a⟩ . out⟨a⟩ . (∃b:int) once spend(b) . out⟨b⟩ . (∃c:int) once prices(c) . out⟨c⟩ . 0
