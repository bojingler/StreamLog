% case: O17
% A partial operator in a query stays in it. With `y = 0`, `all(z : p(x div y, z))` and
% `all(z : w = x div y . p(w, z))` are both `{}`, and `if p(x div y, z)` takes *else*.
% The provisos of the exception: `x - 6` is total with ground operands, so it moves
% before `tabled all` and `path` stays eligible; `(x div 7) + 1` is not total as a whole
% and stays; in `edge(1, w) . p(w + 1, z)` the query itself binds `w`, so `w + 1` stays.
% expands-to: O17.core.sl
% events: set1!{} set1!{} set1!{2,5} set1!{2} set1!{3,6} out!2 ✓
table edge : −int × −int rows (1, 2), (1, 5), (2, 7), (5, 3)
pred p : +int × −int
p(x, z) :- (z = x) . 0
pred path : −int × −int
path(x, y) :- edge(x, y) . 0
ext out : ch(int)
ext set1 : ch(set(int))
main = (∃x:int) (∃y:int) (∃w:int) (∃z:int) (∃s1:set(int)) (∃s2:set(int)) (∃s3:set(int)) (∃s4:set(int)) (∃s5:set(int)) (x = 7) . (y = 0) .
  (s1 = all(z : p(x div y, z))) . set1⟨s1⟩ .
  (s2 = all(z : w = x div y . p(w, z))) . set1⟨s2⟩ .
  (s3 = tabled all(z : path(x - 6, z))) . set1⟨s3⟩ .
  (s4 = all(z : p((x div 7) + 1, z))) . set1⟨s4⟩ .
  (s5 = all(z : edge(1, w) . p(w + 1, z))) . set1⟨s5⟩ .
  if p(x div y, z) then out⟨1⟩ . 0 else out⟨2⟩ . 0
