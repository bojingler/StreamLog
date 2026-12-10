% case: N39
% source: specification §2.6
% expect: reject
% reason: not name-free
pred same : +⋄α × +⋄α
same(x, y) :- ord::eq(x, y) . 0
pred p : +α
p(x) :- same(x, x) . 0
main = 0
