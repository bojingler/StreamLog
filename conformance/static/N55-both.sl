% case: N55
% source: specification §2.6 (the second program: a variable at a record type in `member`)
% expect: reject
% reason: not a constructor pattern
data node = a | b | c | d
pred both : +set(pair(node, node)) × −pair(node, node)
both(e, p) :- member(p, e) . 0
main = (∃t:set(pair(node, node))) (∃p:pair(node, node)) (t = tabled all(p : both({pair(a, b)}, p))) . 0
