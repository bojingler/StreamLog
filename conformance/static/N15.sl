% case: N15
% source: specification §2.6
% expect: reject
% reason: no instance
main = if ord::lt(1, "a") then 0 else 0
