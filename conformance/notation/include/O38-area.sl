% Part of case O38, included by O38-shapes.kl1, which it includes in turn.
include "O38-shapes.kl1"
pred area : +shape × −int
area(square(s), a) :- (a = s * s) . 0
area(rect(w, h), a) :- (a = w * h) . 0
