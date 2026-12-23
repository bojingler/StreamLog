% case: N36
% source: specification §2.6
% expect: accept
proc relay : +ch(α) × +ch(α)
relay(i, o) :- i(x) . o⟨x⟩ . relay(i, o) . 0
main = (νa:ch(int), 1) (νb:ch(int), 1) spawn relay(a, b) . 0
