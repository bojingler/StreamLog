% case: N22
% source: specification §2.6
% expect: reject
% reason: open instance
main = if ord::eq({}, {}) then 0 else 0
