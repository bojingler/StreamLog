% A binary search tree of integers: 5, 2, 8, 1, 9, 3 inserted in this order, then the tree, its
% elements in ascending order, and its depth (a tree of one element has depth 1).
%
%         5
%       /   \
%      2     8
%     / \     \
%    1   3     9
%
% events: tree!node(node(node(leaf,1,leaf),2,node(leaf,3,leaf)),5,node(leaf,8,node(leaf,9,leaf))) elements!cons(1,cons(2,cons(3,cons(5,cons(8,cons(9,nil)))))) depth!3 ✓

include listkit
include numkit

data bst = leaf | node(bst, int, bst)
Ext: tree : ch(bst), elements : ch(list(int)), depth : ch(int)

% The tree with x in it; a number that is there already changes nothing.
pred insert : +int × +bst × −bst
insert(x, leaf, node(leaf, x, leaf)) :- 0
insert(x, node(l, y, r), node(m, y, r)) :- x < y . insert(x, l, m) . 0
insert(x, node(l, y, r), node(l, y, m)) :- x > y . insert(x, r, m) . 0
insert(x, node(l, x, r), node(l, x, r)) :- 0

pred insert_all : +list(int) × +bst × −bst
insert_all([], t, t) :- 0
insert_all([x | xs], t, u) :- (∃m:bst) insert(x, t, m) . insert_all(xs, m, u) . 0

pred in_order : +bst × −list(int)
in_order(leaf, []) :- 0
in_order(node(l, x, r), e) :- (∃a:list(int)) (∃b:list(int)) in_order(l, a) . in_order(r, b) . listkit::append(a, [x | b], e) . 0

pred depth_of : +bst × −int
depth_of(leaf, 0) :- 0
depth_of(node(l, _, r), d) :- (∃a:int) (∃b:int) (∃m:int) depth_of(l, a) . depth_of(r, b) . numkit::max(a, b, m) . (d = m + 1) . 0

P₀ = (∃t:bst) once insert_all([5, 2, 8, 1, 9, 3], leaf, t) . tree⟨t⟩ . (∃e:list(int)) once in_order(t, e) . elements⟨e⟩ . (∃d:int) once depth_of(t, d) . depth⟨d⟩ . 0
