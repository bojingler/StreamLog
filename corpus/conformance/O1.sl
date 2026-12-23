% case: O1
% An expression in a send: its calls go into `once`s before the send, innermost first.
% expands-to: O1.core.sl
% events: out!7 ✓
ext out : ch(int)
main = (∃x:int) (x = 3) . out⟨x * 2 + 1⟩ . 0
