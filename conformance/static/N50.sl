% case: N50
% source: specification §2.6
% expect: reject
% reason: `sum` adds numbers
pred cat : +set(string) × −string
cat(s, t) :- (t = sum{w:string | member(w, s)}) . 0
main = 0
