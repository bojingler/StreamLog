% case: N67
% source: specification §2.6 (the send end, of the type snd(int))
% expect: accept
main = (νc:int, 1) (νd:snd(int), 1) d⟨c⁺⟩ . 0
