% case: P11-min-param
% expect: reject
pred p : −α × +α
p(m, y) :- (m = min{e:α | q(e, y)}) . 0
pred q : −α × +α
q(x, y) :- (x = y) . 0
main = 0
