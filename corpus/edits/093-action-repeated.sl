% case: O5
% Types first: `n + 1` is `int::add` at `int`, `q + 1` is `rat::add` at `rat`, `1 / 2` is
% `rat::div` and gives `1/2`, and `1 + 2` is `int::add`, as literals are read at `int`
% where they can be.
% expands-to: O5.core.sl
% events: outi!4 outq!5/2 outq!1/2 outi!3 ✓
ext outi : ch(int)
ext outq : ch(rat)
main = (∃n:int) (∃q:rat) (n = 3) . (q = 3/2) . outi⟨n + 1⟩ . outq⟨q + 1⟩ . outq⟨1 / 2⟩ . outq⟨1 / 2⟩ . outi⟨1 + 2⟩ . 0
