% case: O23
% Rejected, with its own message: the condition mentions the type parameter `α` only in
% an ascription, so its generated predicate could not mention `α` (§1.9).
% expect: reject
% reason: only in an ascription
pred len : +list(α) × −int
len(_, n) :- (n = 0) . 0
proc q : +int × +list(α)
q(n, _) :- if len(([] : list(α)), n) . n > 0 then 0 else 0
main = q(1, [1]) . 0
