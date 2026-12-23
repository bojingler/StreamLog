% case: N29-control
% source: specification §2.6
% expect: accept
pred wrap : +⋄α × −set(⋄α)
wrap(x, s) :- set::insert(x, {}, s) . 0
main = 0
