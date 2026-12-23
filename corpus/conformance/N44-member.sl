% case: N44
% source: specification §2.6 (the second control: a negated built-in)
% expect: accept
pred out_of : +set(⋄α) × +⋄α
out_of(s, x) :- ¬member(x, s) . 0
main = 0
