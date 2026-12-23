% Fixture of specification §5.1 (backend conformance).
data node  = a | b | c | d
data boxed = box(node)
data arg   = wrap(set(node)) | plain
Ext: report : ch(set(node)),  report2 : ch(set(node)),  reportb : ch(set(boxed)),  reportp : ch(set(pair(node, node))),
     reports : ch(set(string))

table edge : −node × −node          rows (a,b), (a,c), (b,c), (c,d)
table rel  : −node × −node          rows (a,a), (a,b), (b,b), (c,d)
table cyc  : −node × −node          rows (a,b), (b,a)
table tag  : −arg                   row  (plain)
% The rows of `word` are written and loaded in the order "Z", "a", "B".
table word : −string                rows ("Z"), ("a"), ("B")

pred path : −node × −node
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0

pred reach : −node × −node
reach(x, y) :- cyc(x, y) . 0
reach(x, y) :- (∃z:node) cyc(x, z) . reach(z, y) . 0

pred nos : −set(node)

pred copy : +set(node) × −set(node)
copy(i, o) :- (o = i) . 0

pred up : −node × −node
up(x, y) :- cyc(x, y) . ord::lt(x, y) . 0

pred early : −string
early(w) :- word(w) . ord::lt(w, "a") . 0

% case: S7 (specification §5.2), over fixtures/bulk.sl; once for each tabled all in {all, tabled all, @gpu all}.
% script: err(fail) err(poisoned(fail)) ✓ inspect(φ) = Err(fail)
proc worker : prom(set(node))
worker(u) :-
  (∃s:set(node)) (∃y:node)
    (s = tabled all(y : path(a, y))) .
    (s = tabled all(y : path(b, y))) .
    (u := s) . 0

main = (νφ:set(node)) spawn worker(φ!) . wait φ(r) . report⟨r⟩ . 0
