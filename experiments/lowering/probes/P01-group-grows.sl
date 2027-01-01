% case: P01-group-grows
% expect: reject
proc q : +α × prom(int)
q(x, u) :- (νw : std::outcome) (νr : int) group w! q(pair(x, x), r!) . (u := 1) . 0
main = 0
