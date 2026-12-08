% case: N10
% source: specification §2.6
% expect: reject
% reason: not known to be ground
Ext: out : ch(int)
proc emit : +int
emit(n) :- out⟨n⟩ . 0
main = (∃x:int) spawn emit(x) . 0
