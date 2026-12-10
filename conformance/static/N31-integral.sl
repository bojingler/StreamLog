% case: N31-integral
% source: specification §2.6
% expect: reject
% reason: different types, int and rat
pred k : −int
k(x) :- (x = 4/2) . 0
main = 0
