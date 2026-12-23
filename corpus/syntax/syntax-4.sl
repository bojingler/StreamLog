% events: out!7 log!"end" out!1 ✓
% events: log!"end" out!7 out!1 ✓
% events: log!"end" out!1 out!7 ✓
data job = add(int, int) | stop
Ext: out : ch(int), log : ch(string)

proc worker : +rcv(job ; prom(int))
worker(k) :- on k(j ; u) then serve(j, u, k) . 0 else log⟨"end"⟩ . 0

proc serve : +job × prom(int) × +rcv(job ; prom(int))
serve(add(x, y), u, k) :- (∃z:int) int::add(x, y, z) . z > 0 | u := z . worker(k) . 0
serve(_, u, k) :- u := 0 . worker(k) . 0

proc ask : +snd(job ; prom(int))
ask(k) :- (νg:int) g! := 3 . wait g(y) .
    (νf:int) k⟨add(y, 4) ; f!⟩ . show(f) . 0

proc show : +fut(int)
show(f) :- wait f(x) . out⟨x⟩ . 0

P0 = (νc:job ; prom(int), 2) (νd:std::outcome) (νm:int, 1)
    group d! worker(c⁻) . spawn ask(c⁺) .
    wait d(_) . (m⟨1⟩ . 0 | m(x) . out⟨x⟩ . 0)
