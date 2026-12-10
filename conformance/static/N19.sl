% case: N19
% source: specification §2.6
% expect: reject
% reason: open instance
pred len : +list(α) × −int
len(l, n) :- (l = nil) . (n = 0) . 0
len(l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) len(t, m) . int::add(m, 1, n) . 0
main = (∃n:int) once len(nil, n) . 0
