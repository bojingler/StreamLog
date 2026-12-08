% case: G19 (specification §5.1), over fixtures/bulk.sl: a lone query under load. Uncontrolled.
% It applies to `@gpu all` on a backend that batches; a machine that evaluates each request
% at once passes trivially. The run never ends: the harness stops it when it has seen the event.
% script: report!{b,c,d} stop
proc spin : +int
spin(n) :- spin(n) . 0

main = ( (∃s:set(node)) (∃y:node) (s = @gpu all(y : path(a, y))) . report⟨s⟩ . 0
       | spin(0) . 0 )
