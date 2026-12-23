% Fixture of the contract cases (conformance/contract). Not from the specification: see
% the README of this directory.
Ext: out : ch(int),  go : ch(int)

proc show  : +fut(int)
show(f)     :- wait f(r) . out⟨r⟩ . 0
proc late  : prom(int)
late(u)     :- go(x) . (u := x) . 0
proc emit  : +int
emit(n)     :- out⟨n⟩ . 0
proc nop   : +int
nop(n)      :- 0
proc gen   : +int
gen(n)      :- spawn nop(n) . gen(n) . 0
proc send3 : +ch(int)
send3(c)    :- c⟨1⟩ . c⟨2⟩ . c⟨3⟩ . 0
proc put   : +ch(int) × +int
put(c, n)   :- c⟨n⟩ . 0
proc take  : +ch(int)
take(c)     :- c(x) . out⟨x⟩ . 0
proc sink  : +ch(int)
sink(c)     :- c(x) . sink(c) . 0
proc feed  : +ch(int)
feed(c)     :- c⟨0⟩ . feed(c) . 0
proc put_then_emit : +ch(int)
put_then_emit(c) :- c⟨5⟩ . out⟨1⟩ . 0

% case: C8 (not from the specification), over fixtures/contract.sl.
% R-PAR, R-ERROR: a failing component poisons only what it owns. Here it is the first component.
% script: err(fail) quiescent in(go, 4) out!4 ✓
main = (νφ:int) ( (1 = 2) . 0 | ( wait φ(x) . out⟨x⟩ . 0 | go(g) . (φ! := g) . 0 ) )
