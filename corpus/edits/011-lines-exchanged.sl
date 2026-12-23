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

Ext: outo : ch(std::outcome)
data end = se(snd(int)) | re(rcv(int))

pred sending : +end × −snd(int)
sending(e, o) :- (e = se(o)) . 0
pred receiving : +end × −rcv(int)
receiving(e, i) :- (e = re(i)) . 0

proc feed : +snd(int) × +int
feed(o, n) :- o⟨n⟩ . 0
proc feeds : +snd(int) × +int
feeds(o, n) :- o⟨n⟩ . o⟨7⟩ . 0
proc spoil : +snd(int) × +int
spoil(o, n) :- o⟨n⟩ . (1 = 2) . o⟨n⟩ . 0
proc drain : +rcv(int)
drain(i) :- on i(x) then out⟨x⟩ . drain(i) . 0 else outc⟨blue⟩ . 0
proc sip : +rcv(int)
sip(i) :- i(x) . out⟨x⟩ . 0
proc link2 : +rcv(int) × +snd(int)
link2(i, o) :- on i(x) then o⟨x⟩ . link2(i, o) . 0 else 0
proc serve : +rcv(int ; prom(int))
serve(i) :- on i(x ; u) then (u := x) . serve(i) . 0 else 0
proc once_served : +rcv(int ; prom(int))
once_served(i) :- i(x ; u) . (u := x) . 0
proc request : +snd(int ; prom(int)) × prom(int) × +int
request(a, u, n) :- a⟨n ; u⟩ . 0
proc open : +rcv(end)
open(j) :- on j(e) then using(e) . open(j) . 0 else 0
proc using : +end
using(e) :- (∃o:snd(int)) if sending(e, o) then o⟨9⟩ . 0 else (∃i:rcv(int)) once receiving(e, i) . sip(i) . 0
proc try : +int
try(n) :- (n = 1) . out⟨n⟩ . 0
proc crew : +snd(int) × +int
crew(o, n) :- spawn feed(o, n) . spawn try(n) . 0
proc nest : +int
nest(n) :- (νw:std::outcome) group w! try(n) . wait w(r) . outo⟨r⟩ . 0
proc nested : prom(int) × +int
nested(u, n) :- (νw:std::outcome) group w! fill(u, n) . (n = 1) . wait w(r) . outo⟨r⟩ . 0
main = (νa1:int ; prom(int), 1) spawn try(0) . (νe2:int, 2) (νf3:int) on a1⁻(x4 ; u5) then (νw6:std::outcome) group w6! nest(x4) . (νw7:std::outcome) group w7! feeds(e2⁺, 0) . on inp(x8) then (f3! := 2) . (u5 := x8) . 0 else (f3! := 1) . (u5 := x4) . 0 else (f3! := 1) . 0

