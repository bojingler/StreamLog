% case: N45
% source: specification §2.6 (the second program: a predicate that uses itself negatively)
% expect: reject
% reason: `win` uses itself negatively
data node = a | b | c | d
table move : −node × −node
pred win : +node
win(x) :- (∃y:node) move(x, y) . ¬win(y) . 0
main = 0
