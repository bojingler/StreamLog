% case: N71 (control)
% source: specification §2.6, the reason of N71
% expect: accept
% reason: `pile` uses itself at its own parameter
proc pile : +α
pile(x) :- (νφ:std::outcome) group φ! pile(x) . 0
main = 0
