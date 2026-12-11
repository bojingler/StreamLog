% case: O40-module
% Rejected: a module that the standard library does not have.
% expect: reject
% reason: the standard library has no module `lists`
include lists
main = 0
