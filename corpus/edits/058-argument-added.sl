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
pred  sum : +set(pair(int, list(int))) × +list(int) × −int
sum(_, l, n) :- (l = nil) . (n = 0) . 0
sum(_, l, n) :- (∃h:int) (∃t:list(int)) (l = cons(h, t)) . (∃m:int) sum({pair(1, [1])}, t, m) . int::add(h, m, n) . 0
pred  len : +list(α) × −int
len(l, n) :- (l = nil) . (n = 0) . 0
len(l, n) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . (∃m:int) len(t, m) . int::add(m, 1, n) . 0
proc  fwd : +ch(α) × +ch(α)
fwd(i, o) :- i(x) . o⟨x⟩ . 0

% Fixture of specification §5.3, the additions of v0.13 for B35–B45 (channel ends,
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

main =  (νc:int, 1) spawn prod(c⁺) . spawn consume(c⁻, 0) . 0
