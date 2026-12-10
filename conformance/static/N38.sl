% case: N38
% source: specification §2.6
% expect: reject
% reason: is not a name-free type
data bag(⋄α) = bag(set(⋄α))
data wrap(α) = w(bag(α))
main = 0
