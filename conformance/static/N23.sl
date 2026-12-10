% case: N23
% source: specification §2.6
% expect: reject
% reason: own recursive group
data nest(α) = flat(α) | deep(nest(list(α)))
main = 0
