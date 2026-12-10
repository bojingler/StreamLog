% case: N39-control
% source: specification §2.6
% expect: accept
pred same : +⋄α × +⋄α
same(x, y) :- ord::eq(x, y) . 0
pred p : +⋄α
p(x) :- same(x, x) . 0
main = 0
