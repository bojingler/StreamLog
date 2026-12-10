% case: O20-fallback
% Rejected: a sequence that is ill-moded with every parameter an output falls back to `+`
% for what is ground before, and the generated predicate, which then has an input, is not
% eligible.
% expect: reject
% reason: has an input parameter
pred p : +int × −int
p(x, z) :- (z = x) . 0
main = (∃x:int) (∃y:int) (∃s:set(int)) (x = 1) . (s = tabled all(y : p(x, y) . y > 3)) . 0
