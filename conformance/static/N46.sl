% case: N46
% source: specification §2.6
% The specification calls the second variable `d`, which the shared declarations of N19 to
% N55 also declare as a constant of `node`; the symbol classes are disjoint (§1.1), so it
% is `k` here (E4, spec/ERRATA.md).
% expect: reject
% reason: `dist` uses itself negatively
data node = a | b | c | d
table move : −node × −node
pred dist : −node × −int
dist(x, k) :- (∃y:node) move(y, x) . (∃m:int) (m = min{e:int | dist(y, e)}) . int::add(m, 1, k) . 0
main = 0
