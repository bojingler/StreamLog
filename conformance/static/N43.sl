% case: N43
% source: specification §2.6
% expect: reject
% reason: of the negated call
table item : −int
pred np : −int
np(x) :- ¬item(x) . (x = 1) . 0
main = 0
