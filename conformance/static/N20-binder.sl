% case: N20-binder
% source: specification §2.6
% expect: accept
pred len : +list(α) × −int
len(l, n) :- (l = nil) . (n = 0) . 0
len(l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) len(t, m) . int::add(m, 1, n) . 0
main = (∃l:list(int)) (l = nil) . (∃n:int) once len(l, n) . 0
