% case: N50
% source: specification §2.6 (the same at `⋄α` in place of `string`)
% expect: reject
% reason: `sum` adds numbers
pred cat : +set(⋄α) × −⋄α
cat(s, t) :- (t = sum{w:⋄α | member(w, s)}) . 0
main = 0
