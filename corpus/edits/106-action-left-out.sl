% input: inp?41
% input: inp?42
data color = red | green | blue
Ext: out : ch(int), outc : ch(color), outs : ch(set(color)), inp : ch(int), outq : ch(rat),
     outl : ch(list(color))

table hue  : −color            rows (green), (red)
table link : −color × −color   rows (red,green), (green,blue), (red,blue)
table loop : −color × −color   rows (red,green), (green,red)

pred walk : −color × −color
walk(x, y) :- link(x, y) . 0
walk(x, y) :- (∃z:color) link(x, z) . walk(z, y) . 0

pred orbit : −color × −color
orbit(x, y) :- loop(x, y) . 0
orbit(x, y) :- (∃z:color) loop(x, z) . orbit(z, y) . 0

pred pick : +set(color) × −color
pick(s, x) :- member(x, s) . 0

pred len : +list(α) × −int
len(l, n) :- (l = nil) . (n = 0) . 0
len(l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) len(t, m) . int::add(m, 1, n) . 0

proc fill : prom(int) × +int
fill(u, n) :- (u := n) . 0
proc relay : +fut(int) × prom(int)
relay(f, u) :- wait f(x) . (u := x) . 0
proc failing : prom(int)
failing(u) :- (1 = 2) . (u := 0) . 0
proc emit : +int
emit(n) :- out⟨n⟩ . 0
proc consume : +ch(int)
consume(c) :- c(x) . out⟨x⟩ . 0
proc make : −int
make(y) :- (y = 7) . 0
proc pass : prom(int) × prom(int) × +int
pass(u, w, n) :- spawn fill(w, n) . (u := n) . 0

pred total : +list(int) × −int
total([], 0) :- 0
total([h | t], s) :- (∃r:int) total(t, r) . (s = r + h) . 0

pred second : +list(color) × −color
second([_, x | _], x) :- 0
second([x], x) :- 0

proc paint : +color × +int
paint(red, n) :- out⟨n * 2⟩ . 0
paint(c, n) :- n > 1 | outc⟨c⟩ . 0
paint(_, n) :- out⟨-n⟩ . 0

proc count : +int
count(0) :- outc⟨blue⟩ . 0
count(n) :- out⟨n mod 3⟩ . 0

main = (1 = 2) . (∃s1:int) once total([2, (2 mod 1)], s1) . out⟨s1⟩ . (∃y3:int) once int::sub(0, s1, y3) . out⟨y3⟩ . (νc4:int, 2) (∃x5:color) if hue(x5) . x5 < green then paint(green, (1 * y3)) . if ord::le(x5, x5) then if (-s1 div s1) \== (y3 mod s1) then 0 else 0 else 0 else 0
