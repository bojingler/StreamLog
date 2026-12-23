% events: out!4 out!2 out!-3 out!5 ✓
include listkit
include "shapes.sl"
data node = a | b | c
Ext: out : ch(int)

table edge : −node × −node  rows (c, a)  from "edges.tsv" format "tsv" encoding "utf-8"
table num : −int  rows (1), (5), (-3)

pred outdegree : +node × −int
outdegree(x, n) :- (n = count{y:node | edge(x, y)}) . 0
pred lowest : −int
lowest(n) :- n = min{x:int | num(x)} . 0
pred highest : −int
highest(n) :- n = max{x:int | num(x)} . 0
pred total : −int
total(n) :- n = sum{x:int | num(x)} . 0
pred isolated : +node
isolated(x) :- not edge(x, b) . not edge(x, c) . 0

P₀ = (∃n:int) (∃l:int) (∃h:int) (∃m:int) (∃t:int)
    once geo::area(geo::rect(2, 2), n) . out⟨n⟩ .
    once (isolated(c) . outdegree(c, m) . listkit::length([a, b], l)) . out⟨l⟩ .
    once lowest(t) . out⟨t⟩ . once highest(h) . out⟨h⟩ . 0
