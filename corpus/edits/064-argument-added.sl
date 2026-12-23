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

pred len : +set(list(int)) × +list(α) × −int
len(_, l, n) :- (l = nil) . (n = 0) . 0
len(_, l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) len({[1, 2], []}, t, m) . int::add(m, 1, n) . 0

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

main = (∃n1:int) once len({[1, 2], []}, cons(blue, nil), n1) . out⟨n1⟩ . out⟨n1⟩ . ( spawn emit(0) . (1 = 2) . ( (∃y2:int) once int::mul(2, 1, y2) . out⟨y2⟩ . (∃q3:rat) once rat::add(-1, 2, q3) . outq⟨q3⟩ . 0 | 0 ) | 0 )
