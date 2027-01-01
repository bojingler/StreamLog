% case: P05-all-member
% expect: reject
main = (∃s:set(int)) (∃x:int) (s = tabled all(x : member(x, {1, 2}))) . 0
