% case: P18-dest-channel
% expect: reject
main = (νc : ch(int), 1) (∃x:ch(int)) ({} = all(x : p(x))) . 0
pred p : −ch(int)
p(x) :- p(x) . 0
