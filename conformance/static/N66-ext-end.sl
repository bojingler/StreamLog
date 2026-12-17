% case: N66
% source: specification §2.6 (an end of a channel of Ext)
% expect: reject
% reason: has ends
Ext: out : ch(int)
main = out⁺⟨1⟩ . 0
