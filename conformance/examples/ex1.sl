% Example 1 (specification §3.8): futures and channels.
% events: out!pair(42,done) ✓
data atom = done
data pr   = pair(int, atom)
Ext: out : ch(pr)

P₀ = (νφ:int)(νc:atom, 2)( (φ! := 42) . c⟨done⟩ . 0
                          | wait φ(x) . c(y) . out⟨pair(x, y)⟩ . 0 )
