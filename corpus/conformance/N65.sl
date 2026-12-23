% case: N65
% source: specification §2.6, with try of §5.3
% expect: accept
proc try : +int
try(n) :- (n = 1) . 0
main = (νφ:std::outcome) group φ! try(1) . wait φ(o) . 0
