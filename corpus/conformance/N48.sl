% case: N48
% source: specification §2.6
% expect: accept
data node = a | b | c | d
table move : −node × −node
pred deg : −node × −int
deg(x, n) :- (∃w:node) move(x, w) . (n = count{y:node | move(x, y)}) . 0
main = 0
