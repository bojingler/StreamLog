% case: N52
% source: specification §2.6 (the control: with `all` the process is accepted, and its search diverges)
% expect: accept
pred n : −int
n(x) :- (x = 0) . 0
n(x) :- (∃y:int) n(y) . int::add(y, 1, x) . 0
main = (∃s:set(int)) (∃x:int) (s = all(x : n(x))) . 0
