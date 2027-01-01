% unit: 3.3:017 3.1:057
% The server of §3.10 with the ends of its channel, as the section describes it since v0.13.14: it ends by itself.
ext out : ch(int)
data req = get(ch(int))
proc handle : +req × +int
handle(m, n) :- (∃r:ch(int)) (m = get(r)) . r⟨n⟩ . 0
proc server : +rcv(req) × +int
server(inbox, n) :- on inbox(m) then spawn handle(m, n) . server(inbox, n) . 0 else 0
proc client : +snd(req)
client(inbox) :- (νreply:int, 1) inbox⟨get(reply)⟩ . reply(v) . out⟨v⟩ . 0
% events: out!7 out!7 ✓
main = (νinbox:req, 4) spawn server(inbox⁻, 7) . spawn client(inbox⁺) . spawn client(inbox⁺) . 0
