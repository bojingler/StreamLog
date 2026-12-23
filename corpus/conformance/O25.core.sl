% The expansion of O25: each pattern an equation at the front of the body, the output
% pattern of `app` once more at the end.
ext out : ch(int)
ext lists : ch(list(int))
pred len : +list(int) × −int
len(y1, y2) :- (y1 = nil) . (y2 = 0) . 0
len(y1, n) :- (∃_4:int) (∃t:list(int)) (y1 = cons(_4,t)) . (∃m:int) len(t, m) . (∃t_40:int) int::add(m, 1, t_40) . (n = t_40) . 0
pred app : +list(int) × +list(int) × −list(int)
app(y1, m, y3) :- (y1 = nil) . (y3 = m) . 0
app(y1, m, y3) :- (∃h:int) (∃t:list(int)) (∃u:list(int)) (y1 = cons(h,t)) . (y3 = cons(h,u)) . app(t, m, u) . (y3 = cons(h,u)) . 0
pred elem : −int × +list(int)
elem(x, y2) :- (∃_18:list(int)) (y2 = cons(x,_18)) . 0
elem(x, y2) :- (∃_21:int) (∃t:list(int)) (y2 = cons(_21,t)) . elem(x, t) . 0
main = (∃n:int) once len(cons(4,cons(5,cons(6,nil))), n) . out⟨n⟩ . (∃r:list(int)) once app(cons(1,cons(2,nil)), cons(3,nil), r) . lists⟨r⟩ . (∃x:int) once elem(x, cons(7,cons(8,nil))) . out⟨x⟩ . 0
