% case: N47
% source: specification §2.6
% expect: reject
% reason: is in the group of the aggregate
data node = a | b | c | d
table move : −node × −node
pred deg : −node × −int
deg(x, n) :- (n = count{y:node | move(x, y)}) . 0
main = 0
