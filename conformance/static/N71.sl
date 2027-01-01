% case: N71
% source: specification §2.6
% expect: reject
% reason: own recursive group
proc pile : +α
pile(x) :- (νφ:std::outcome) group φ! pile(cons(x, nil)) . 0
main = 0
