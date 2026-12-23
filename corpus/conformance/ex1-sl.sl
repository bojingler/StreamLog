% Example 1 (specification §3.8): futures and channels.
% events: out!pair(42,done) ✓
data atom = done
Ext: out : ch(pair(int, atom))          % pair is the prelude type (§1.9)

P₀ = (νφ:int)(νc:atom, 2)( (φ! := 42) . c⟨done⟩ . 0
                          | wait φ(x) . c(y) . out⟨pair(x, y)⟩ . 0 )
