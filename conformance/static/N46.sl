% case: N46
% source: specification §2.6
% expect: reject
% reason: `dist` uses itself negatively
data node = a | b | c | d
table move : −node × −node
pred dist : −node × −int
dist(x, k) :- (∃y:node) move(y, x) . (∃m:int) (m = min{e:int | dist(y, e)}) . int::add(m, 1, k) . 0
main = 0
