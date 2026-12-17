% case: N60
% source: specification §2.6
% expect: reject
% reason: moved into a message
main = (νφ:int) (νc:int ; prom(int), 1) c⟨0 ; φ!⟩ . (φ! := 1) . 0
