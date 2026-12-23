% events: out!{2,3} out!{2,3} out!{1} say!"b" ✓
Ext: out : ch(set(int)), say : ch(string)
table edge : −int × −int  rows (1, 2), (2, 3), (3, 1)
pred path : −int × −int
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:int) edge(x, z) . path(z, y) . 0
pred small : −int
small(x) :- (∃y:int) edge(x, y) . x =< 2 . x ≤ 2 . x < 3 . 2 > x . 3 >= x . 3 ≥ x . x == 1 . x \== 0 . x ≠ 5 . 0

main = (∃s:set(int)) (∃t:set(int)) (∃u:set(int)) (∃y:int)
    (s = tabled all(y : path(1, y) . y mod 4 > 1)) . out⟨s⟩ .
    (u = all(y : small(y))) . out⟨u⟩ .
    (t = @gpu all(y : path(1, y) . y > 1)) . out⟨t⟩ .
    if ({} : set(int)) = {1} . 7 div 2 == 3 then say⟨"a"⟩ . 0
    else ((-1 / 2 : rat) = -1/2) . say⟨"b"⟩ . 0
