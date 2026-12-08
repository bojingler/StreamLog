% case: N07
% source: specification §2.6
% expect: reject
% reason: cannot be spawned
Ext: out : ch(int)
proc make : −int
make(y) :- (y = 7) . 0
main = (∃x:int) spawn make(x) . out⟨x⟩ . 0
