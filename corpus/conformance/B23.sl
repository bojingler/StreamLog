% Fixture of specification §5.3 (behavioural controls).
Ext: out : ch(int),  outq : ch(rat),  outl : ch(list(int))

table item : −int          rows (2), (1)
pred  two  : −int
two(x) :- item(x) . (x = 2) . 0
pred  absent : −int
absent(x) :- item(x) . (x = 3) . 0
pred  lead : −int
lead(x) :- (x = 4) . 0
lead(x) :- lead(x) . 0
pred  pick2 : +set(int) × −int
pick2(s, x) :- member(x, s) . (x = 2) . 0
pred  big : −int
big(x) :- item(x) . ord::lt(1, x) . 0
pred  between : +int × +int × −int
between(l, h, x) :- ord::le(l, h) . (x = l) . 0
between(l, h, x) :- ord::lt(l, h) . (∃m:int) int::add(l, 1, m) . between(m, h, x) . 0
pred  sum : +list(int) × −int
sum(l, n) :- (l = nil) . (n = 0) . 0
sum(l, n) :- (∃h:int) (∃t:list(int)) (l = cons(h, t)) . (∃m:int) sum(t, m) . int::add(h, m, n) . 0
pred  len : +list(α) × −int
len(l, n) :- (l = nil) . (n = 0) . 0
len(l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) len(t, m) . int::add(m, 1, n) . 0
proc  fwd : +ch(α) × +ch(α)
fwd(i, o) :- i(x) . o⟨x⟩ . 0

main =  (∃q:rat) (∃n:int) (∃d:int) once rat::make(3, -6, q) . once rat::num(q, n) . once rat::den(q, d) . out⟨n⟩ . out⟨d⟩ . (∃p:rat) once rat::mul(q, -4, p) . outq⟨p⟩ . 0
