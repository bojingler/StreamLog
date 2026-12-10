% case: N31-literal
% source: specification §2.6
% expect: reject
% reason: different types, int and rat
pred k : −int
k(x) :- (x = 1/2) . 0
main = 0
