% case: N09
% source: specification §2.6
% expect: accept
Ext: out : ch(int)
proc fill : prom(int)
fill(u) :- (u := 7) . 0
main = (νφ:int) spawn fill(φ!) . wait φ(r) . out⟨r⟩ . 0
