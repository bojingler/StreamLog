% case: O18-channels
% Rejected: `==` on channels, which are not name-free; `=` links them (O18).
% expect: reject
% reason: which is not name-free
ext c : ch(int)
ext d : ch(int)
main = if c == d then c⟨1⟩ . 0 else d⟨1⟩ . 0
