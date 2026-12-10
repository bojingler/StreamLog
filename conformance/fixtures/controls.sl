% Fixture of specification §5.3 (behavioural controls).
Ext: out : ch(int)

table item : −int          rows (2), (1)
pred  two  : −int
two(x) :- item(x) . (x = 2) . 0
pred  none : −int
none(x) :- item(x) . (x = 3) . 0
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
