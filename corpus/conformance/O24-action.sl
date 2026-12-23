% case: O24-action
% The same equation as an action is accepted: it links the two variables.
% expands-to: O24-action.core.sl
% events: ✓
main = (∃x:int) (∃y:int) (x = y) . (y = 3) . 0
