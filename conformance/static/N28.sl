% case: N28
% source: specification §2.6
% expect: reject
% reason: no instance
pred same : +⋄α × +⋄α
same(x, y) :- ord::eq(x, y) . 0
proc q : +ch(int)
q(c) :- if same(c, c) then 0 else 0
main = 0
