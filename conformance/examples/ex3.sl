% Example 3 (specification §3.10): a server that spawns a handler per request.
% events: out!7 out!7 δ
data req = get(ch(int))
Ext: out : ch(int)

proc handle : +req × +int
handle(m, n) :- (∃r:ch(int)) (m = get(r)) . r⟨n⟩ . 0

proc server : +ch(req) × +int
server(inbox, n) :- inbox(m) . spawn handle(m, n) . server(inbox, n) . 0

proc client : +ch(req)
client(inbox) :- (νreply:int, 1) inbox⟨get(reply)⟩ . reply(v) . out⟨v⟩ . 0

P₀ = (νinbox:req, 4) spawn server(inbox, 7) . spawn client(inbox) . spawn client(inbox) . 0
