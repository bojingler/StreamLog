% case: N40-beside
% source: specification §2.6 (N40: a program may declare `len` beside it; they are two predicates)
% expect: accept
pred lists::len : +list(α) × −int
lists::len(l, n) :- (l = nil) . (n = 0) . 0
lists::len(l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) lists::len(t, m) . int::add(m, 1, n) . 0
pred len : +list(α) × −int
len(l, n) :- (l = nil) . (n = 0) . 0
len(l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) len(t, m) . int::add(m, 1, n) . 0
main = (∃n:int) once lists::len(cons(1, nil), n) . (∃k:int) once len(cons(1, nil), k) . 0
