% case: N70-zero
% source: specification §2.6 (v0.13.11)
% expect: reject
% reason: has a leading zero
Ext: out : ch(int)
main = out⟨00⟩ . 0
