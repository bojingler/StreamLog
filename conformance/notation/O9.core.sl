% The expansion of O9.
data color = red | green | blue
ext out : ch(int)
main = once ord::lt("abc", "abd") . out⟨1⟩ . once ord::lt(red, blue) . out⟨2⟩ . once ord::ne(green, blue) . out⟨3⟩ .
  once ord::lt({1, 2}, {1, 3}) . out⟨4⟩ . once ord::lt(pair(1, red), pair(1, green)) . out⟨5⟩ .
  if ord::le({3}, {1, 2}) then out⟨0⟩ . 0 else out⟨6⟩ . 0
