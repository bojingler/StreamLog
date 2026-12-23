% case: N70
% source: specification §2.6 (v0.13.11)
% expect: reject
% reason: has a leading zero
Ext: out : ch(int)
main = out⟨007⟩ . 0
