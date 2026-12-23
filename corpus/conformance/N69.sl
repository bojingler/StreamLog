% case: N69
% source: specification §2.6 (the control of N68: the names are reserved as type names only)
% expect: accept
pred fut : −int
fut(x) :- (x = 1) . 0
main = (∃x:int) once fut(x) . 0
