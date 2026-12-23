% case: N63
% source: specification §2.6 (the then-branch uses u; the else-branch is typed without it)
% expect: accept
main = (νc:int ; prom(int), 1) on c(x ; u) then (u := x) . 0 else 0
