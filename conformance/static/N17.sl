% case: N17
% source: specification §2.6
% expect: accept
pred inc : +int × −int
inc(x, y) :- int::add(x, 1, y) . 0
main = 0
