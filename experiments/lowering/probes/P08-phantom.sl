% case: P08-phantom
% expect: reject
data ph(α) = ph
main = (∃s:set(ph(ch(int)))) (s = {}) . 0
