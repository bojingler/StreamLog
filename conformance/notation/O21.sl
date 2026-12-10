% case: O21
% Signs. After a complete operand `-` is binary (`x -3`, `x-3`); where a term may begin
% it is a sign, part of a numeral after it, even with a space (`f(- 3)`), and negation
% otherwise (`-x`).
% expands-to: O21.core.sl
% events: out!2 out!2 out!8 outb!f(-3) outb!f(-3) out!-5 outl!cons(1,cons(-2,nil)) outs!{-1,2} out!-1 out!-1 ✓
data box = f(int)
ext out : ch(int)
ext outb : ch(box)
ext outl : ch(list(int))
ext outs : ch(set(int))
main = (∃x:int) (νφ:int) (x = 5) . out⟨x -3⟩ . out⟨x-3⟩ . out⟨x - -3⟩ . outb⟨f(-3)⟩ . outb⟨f(- 3)⟩ . out⟨-x⟩ .
  outl⟨[1, -2]⟩ . outs⟨{-1, 2}⟩ . out⟨-1⟩ . (φ! := -1) . wait φ(v) . out⟨v⟩ . 0
