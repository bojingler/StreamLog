% case: N25
% source: specification §2.6
% expect: accept
pred alt : +list(α) × +list(β) × −int
alt(x, y, n) :- (x = nil) . (n = 0) . 0
alt(x, y, n) :- (∃h:α) (∃t:list(α)) (x = cons(h, t)) . (∃m:int) alt(y, t, m) . int::add(m, 1, n) . 0
main = (∃n:int) once alt((cons(1, nil) : list(int)), (cons("a", nil) : list(string)), n) . 0
