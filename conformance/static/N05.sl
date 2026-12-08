% case: N05
% source: specification §2.6
% expect: reject
% reason: pairwise distinct
proc twice : prom(int) × prom(int)
twice(u, v) :- (u := 0) . (v := 0) . 0
main = (νφ:int) twice(φ!, φ!) . 0
