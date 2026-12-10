% case: N26
% source: specification §2.6
% expect: reject
% reason: no instance
pred same : +α × +α
same(x, y) :- ord::eq(x, y) . 0
main = 0
