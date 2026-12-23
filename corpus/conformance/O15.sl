% case: O15
% List notation: `[]` is `nil` and `[h | t]` is `cons(h, t)`; an element may be an
% expression; `([] : list(int))` determines an instance. An input line may use the list
% notation; outputs keep the constructor form.
% expands-to: O15.core.sl
% events: quiescent in(inl, [1,2,3]) outl!cons(0,cons(9,cons(1,cons(2,cons(3,nil))))) out!3 out!0 ✓
ext inl : ch(list(int))
ext outl : ch(list(int))
ext out : ch(int)
pred len : +list(α) × −int
len(l, n) :- (l = []) . (n = 0) . 0
len(l, n) :- (∃h:α) (∃t:list(α)) (l = [h | t]) . (∃m:int) len(t, m) . (n = m + 1) . 0
main = (∃l:list(int)) (∃n:int) (∃k:int) inl(l) . outl⟨[0, 4 + 5 | l]⟩ . once len(l, n) . out⟨n⟩ .
  once len(([] : list(int)), k) . out⟨k⟩ . 0
