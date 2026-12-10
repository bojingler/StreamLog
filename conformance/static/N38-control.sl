% case: N38-control
% source: specification §2.6
% expect: accept
data bag(⋄α) = bag(set(⋄α))
data wrap(⋄α) = w(bag(⋄α))
main = 0
