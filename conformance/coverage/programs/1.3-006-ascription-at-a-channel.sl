% unit: 1.3:006
% expect: reject
% reason: expected an action
% The position of a channel is no term, so it takes no ascription (since v0.13.15 by name).
ext out : ch(int)
main = (out : ch(int))⟨1⟩ . 0
