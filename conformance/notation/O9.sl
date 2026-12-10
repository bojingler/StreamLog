% case: O9
% Comparisons on strings, constructors, constructor terms and sets: the canonical order
% (§1.8). Constants of a data type are ordered as declared; sets as their ascending
% sequences of elements.
% expands-to: O9.core.sl
% events: out!1 out!2 out!3 out!4 out!5 out!6 ✓
data color = red | green | blue
ext out : ch(int)
main = once "abc" < "abd" . out⟨1⟩ . once red < blue . out⟨2⟩ . once green \== blue . out⟨3⟩ .
  once {1, 2} < {1, 3} . out⟨4⟩ . once pair(1, red) < pair(1, green) . out⟨5⟩ .
  if {3} =< {1, 2} then out⟨0⟩ . 0 else out⟨6⟩ . 0
