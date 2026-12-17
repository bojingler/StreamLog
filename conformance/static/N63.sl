% case: N63
% source: specification §2.6
% expect: reject
% reason: is never used
main = (νc:int ; prom(int), 1) on c(x ; u) then 0 else 0
