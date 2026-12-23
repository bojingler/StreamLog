% case: N70-denominator
% source: specification §2.6 (v0.13.11)
% expect: reject
% reason: has a leading zero
main = (∃q:rat) (q = 1/02) . 0
