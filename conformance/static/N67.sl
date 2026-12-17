% case: N67
% source: specification §2.6
% expect: reject
% reason: snd(int)
main = (νc:int, 1) (νd:snd(int), 1) d⟨c⟩ . 0
