% case: N40
% source: specification §2.6
% expect: accept
pred lists::len : +list(α) × −int
lists::len(l, n) :- (l = nil) . (n = 0) . 0
lists::len(l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) lists::len(t, m) . int::add(m, 1, n) . 0
main = (∃n:int) once lists::len(cons(1, nil), n) . 0
