% case: N44
% source: specification §2.6
% expect: accept
table item : −int
pred np : −int
np(x) :- (x = 1) . ¬item(x) . 0
main = 0
