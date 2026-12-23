% Fixture of specification §5.2 (spawn conformance).
Ext: out : ch(int),  go : ch(int),  go2 : ch(int)

proc show  : +fut(int)
show(f)     :- wait f(r) . out⟨r⟩ . 0
proc late  : prom(int)
late(u)     :- go(x) . (u := x) . 0
proc d2    : prom(int)
d2(u)       :- spawn late(u) . 0
proc d1    : prom(int)
d1(u)       :- spawn d2(u) . 0
proc start : prom(int)
start(u)    :- spawn late(u) . 0
proc split : prom(int) × prom(int)
split(u, w) :- spawn late(w) . go2(x) . (x = 0) . (u := x) . 0
proc emit  : +int
emit(n)     :- out⟨n⟩ . 0
proc nop   : +int
nop(n)      :- 0
proc gen   : +int
gen(n)      :- spawn nop(n) . gen(n) . 0
proc fork  : +int
fork(n)     :- spawn fork(n) . fork(n) . 0

main =  (νφ:int) (νψ:int) spawn late(φ!) . spawn show(φ) . (1 = 2) . spawn show(ψ) . (ψ! := 0) . 0
