% case: O7
% Precedence and associativity: `-` associates to the left, `*` binds tighter than `+`,
% a sign before a numeral is part of the literal, and negation binds tightest.
% expands-to: O7.core.sl
% events: out!-4 out!14 out!-6 out!-6 out!20 ✓
ext out : ch(int)
main = (∃x:int) (x = 2) . out⟨1 - 2 - 3⟩ . out⟨2 + 3 * 4⟩ . out⟨-2 * 3⟩ . out⟨-x * 3⟩ . out⟨(2 + 3) * 4⟩ . 0
