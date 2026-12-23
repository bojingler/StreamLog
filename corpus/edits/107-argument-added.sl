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
proc produce : +ch(int) × +int
produce(c, n) :- c⟨n⟩ . 0
proc consume : +ch(int)
consume(c) :- c(x) . out⟨x⟩ . 0
proc make : −int
make(y) :- (y = 7) . 0
proc pass : prom(int) × prom(int) × +int
pass(u, w, n) :- spawn fill(w, n) . (u := n) . 0

pred total : +set(list(int)) × +list(int) × −int
total(_, [], 0) :- 0
total(_, [h | t], s) :- (∃r:int) total({[1, 2], []}, t, r) . (s = r + h) . 0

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

main = spawn emit(1) . (∃x1:color) if hue(x1) . x1 == red then outl⟨[x1 | [x1, x1]]⟩ . (∃x3:color) once (hue(x3) . x3 \== x1) . outc⟨x3⟩ . (∃x5:color) once second([red, blue, green], x5) . outc⟨x5⟩ . (∃x6:int) make(x6) . (∃x7:color) if link(x3, x7) . x7 >= x5 then (∃r10:rat) (r10 = (2/1 * 2)) . 0 else 0 else 0
