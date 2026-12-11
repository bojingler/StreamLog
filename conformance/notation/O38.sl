% case: O38
% A program from three files in the two syntaxes. This file includes
% `include/O38-shapes.kl1` twice; that file includes `O38-area.sl`, which includes it
% again. Each file is read once, so each declaration stands once. Printed, the program is
% this file with its include lines.
% events: out!9 out!6 ✓
include "include/O38-shapes.kl1"
include "include/O38-shapes.kl1"
ext out : ch(int)
main = (∃a:int) once area(square(3), a) . out⟨a⟩ . (∃b:int) once area(rect(2, 3), b) . out⟨b⟩ . 0
