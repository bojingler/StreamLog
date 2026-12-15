% case: N51
% source: specification §2.6
% expect: accept
pred least : +set(⋄α) × −⋄α
least(s, m) :- (m = min{w:⋄α | member(w, s)}) . 0
main = 0
