% case: N27
% source: specification §2.6
% expect: accept
pred same : +⋄α × +⋄α
same(x, y) :- ord::eq(x, y) . 0
main = 0
