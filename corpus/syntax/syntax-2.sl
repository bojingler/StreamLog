% events: size!3 ends!{c} names!cons("x",nil) ✓
data node = a | b | c
data tree(α) = leaf | fork(tree(α), α, tree(α))
ext size : ch(int), ends : ch(set(node))
Ext: names : ch(list(string))

table edge : −node × −node  rows (a, b), (b, c)
table cost : −node × −rat  row (a, 1/2), (b, -3)

pred nodes : +tree(α) × −int
nodes(leaf, 0) :- 0
nodes(fork(l, _, r), n) :- (∃i:int) (∃j:int) nodes(l, i) . nodes(r, j) . n = i + j + 1 . 0

pred leaves : +node
leaves(x) :- edge(x, _) . 0

pred sink : −node
sink(x) :- edge(_, x) . ¬leaves(x) . 0

main = (∃n:int) (∃s:set(node)) (∃y:node)
    once nodes(fork(fork(leaf, 1, leaf), 2, fork(leaf, 3, leaf)), n) . size⟨n⟩ .
    s = all(y : sink(y)) . ends⟨s⟩ .
    names⟨["x" | []]⟩ . 0
