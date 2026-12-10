% case: N31
% source: specification §2.6
% expect: reject
% reason: has type rat, expected int
pred h : +rat × −int
h(q, z) :- int::add(q, 1, z) . 0
main = 0
