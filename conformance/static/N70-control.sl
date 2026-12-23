% case: N70-control
% source: specification §2.6 (v0.13.11; what N70 accepts)
% expect: accept
Ext: out : ch(int)
main = out⟨7⟩ . out⟨0⟩ . out⟨-0⟩ . (∃q:rat) (q = 0/2) . 0
