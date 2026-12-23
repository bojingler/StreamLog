% events: out!green ✓
data color = red | green | blue
Ext: out : ch(color)

proc pick : prom(color)
pick(u) :- (u := green) . 0

P₀ = (νφ:color) spawn pick(φ!) . wait φ(c) . out⟨c⟩ . 0
