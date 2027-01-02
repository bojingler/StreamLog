% Fixture of specification §5.3, the additions of v0.13 for B35–B47 (channel ends,
% capabilities in messages, groups). The runner reads it after fixtures/controls.sl, whose
% `Ext` line it extends with `outo`. The consumer of B35 and B36 is `consume`, as v0.13.1
% has it (spec/ERRATA.md, E5: v0.13 called it `cons`, a name of the prelude).
Ext: outo : ch(std::outcome)

proc  prod : +snd(int)
prod(o) :- o⟨1⟩ . o⟨2⟩ . o⟨3⟩ . 0
proc  bad : +snd(int)
bad(o) :- o⟨1⟩ . (1 = 2) . o⟨2⟩ . 0
proc  consume : +rcv(int) × +int
consume(i, a) :- on i(x) then (∃b:int) once int::add(a, x, b) . consume(i, b) . 0 else out⟨a⟩ . 0
proc  ask : +snd(int ; prom(int)) × prom(int)
ask(s, u) :- (νφ:int) s⟨7 ; φ!⟩ . (u := 0) . wait φ(r) . out⟨r⟩ . 0
proc  idle : +rcv(int ; prom(int)) × +fut(int)
idle(i, g) :- wait g(z) . stop(i) . 0
proc  stop : +rcv(int ; prom(int))
stop(i) :- 0
proc  try : +int
try(n) :- (n = 1) . 0
proc  sup : +int
sup(n) :- (νφ:std::outcome) group φ! try(n) . wait φ(o) .
          if ord::eq(o, std::done) then out⟨n⟩ . 0 else (∃m:int) once int::add(n, 1, m) . sup(m) . 0
proc  duo : +fut(int)
duo(f) :- spawn stuck(f) . (1 = 2) . 0
proc  stuck : +fut(int)
stuck(f) :- wait f(x) . out⟨x⟩ . 0
proc  inner : +int
inner(n) :- (νφ:std::outcome) group φ! try(n) . wait φ(o) . outo⟨o⟩ . 0
data  hreq = hget(ch(int))
proc  hreply : +hreq × +int
hreply(m, n) :- (∃r:ch(int)) (m = hget(r)) . r⟨n⟩ . 0
proc  hserve : +rcv(hreq) × +int
hserve(i, n) :- on i(m) then spawn hreply(m, n) . hserve(i, n) . 0 else 0
proc  hclient : +snd(hreq)
hclient(o) :- (νq:int, 1) o⟨hget(q)⟩ . q(v) . out⟨v⟩ . 0
