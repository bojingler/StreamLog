% case: N41-call
% source: specification §2.6 (the third program of N41)
% expect: reject
% reason: reserved namespace
main = (∃t:int) once std::now(t) . 0
