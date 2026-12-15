% case: N50
% source: specification §2.6 (`min` at an unrestricted parameter)
% expect: reject
% reason: selects by the canonical order, which is defined on name-free types
pred elem : −α × +list(α)
elem(x, l) :- (∃t:list(α)) (l = cons(x, t)) . 0
elem(x, l) :- (∃h:α) (∃t:list(α)) (l = cons(h, t)) . elem(x, t) . 0
pred least : +list(α) × −α
least(l, m) :- (m = min{w:α | elem(w, l)}) . 0
main = 0
