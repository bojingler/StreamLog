% case: N13
% source: specification §2.6
% expect: reject
% reason: not known to be ground
pred p : −int
p(x) :- (∃y:int) int::add(y, 1, x) . 0
main = 0
