% case: N24
% source: specification §2.6
% expect: reject
% reason: own recursive group
pred grow : +α
grow(x) :- grow(cons(x, nil)) . 0
main = 0
