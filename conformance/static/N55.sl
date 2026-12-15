% case: N55
% source: specification §2.6
% expect: reject
% reason: occurs in the call of `set::card`
data node = a | b | c | d
pred size : +set(node) × −int
size(s, n) :- set::card(s, n) . 0
main = (∃t:set(int)) (∃n:int) (t = tabled all(n : size({a}, n))) . 0
