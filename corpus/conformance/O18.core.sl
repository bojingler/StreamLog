% The expansion of O18.
ext out : ch(int)
pred main_if1 : −int × +int
main_if1(y, x) :- (y = x) . 0
pred main_if2 : +int
main_if2(x) :- (x = 4) . 0
main = (∃x:int) (∃y:int) (∃k:ch(int)) (x = 3) . (k = out) .
  if main_if1(y, x) then out⟨y⟩ . if ord::eq(x, 3) then out⟨1⟩ . if main_if2(x) then out⟨9⟩ . 0 else out⟨2⟩ . k⟨5⟩ . 0 else out⟨0⟩ . 0 else out⟨0⟩ . 0
