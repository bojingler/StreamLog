% case: P02-spawn-grows
% expect: reject
proc q : +α
q(x) :- spawn q(pair(x, x)) . 0
main = 0
