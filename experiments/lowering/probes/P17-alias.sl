% case: P17-alias
% expect: reject
proc q : −int
q(x) :- (∃y:int) (x = y) . (y = 1) . 0
main = 0
