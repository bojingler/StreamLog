% case: N08
% source: specification §2.6
% expect: reject
% reason: more than once
proc fill : prom(int)
fill(u) :- (u := 7) . 0
main = (νφ:int) spawn fill(φ!) . (φ! := 0) . 0
