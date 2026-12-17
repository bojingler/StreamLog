% case: N64
% source: specification §2.6, with try of §5.3
% expect: reject
% reason: moved to a group
proc try : +int
try(n) :- (n = 1) . 0
main = (νφ:std::outcome) group φ! try(1) . (φ! := std::done) . 0
