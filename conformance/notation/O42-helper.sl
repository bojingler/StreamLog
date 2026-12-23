% case: O42-helper
% Rejected (§1.1, L2): the module has this predicate for itself, and it is no public name.
% expect: reject
% reason: `listkit::reverse_onto` is not a public name of the module `listkit`
include listkit
main = (∃r:list(int)) once listkit::reverse_onto(cons(1, nil), nil, r) . 0
