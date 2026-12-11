% case: O31-bar
% The guard bar in the formal syntax, written in ASCII. `x < y | …` begins a guard, `c<v> . …`
% a send: the parser tells them apart by looking for a `|` at bracket depth zero before the
% clause ends.
% events: out!1 out!3 out!5 ✓
ext out : ch(int)
proc pick : +int * +int
pick(x, y) :- x < y | out<x> . 0
pick(_, y) :- out<y> . 0
proc relay : +ch(int) * +int
relay(c, v) :- c<v> . 0
main = pick(1, 2) . pick(4, 3) . relay(out, 5) . 0
