% The module mapkit of the standard library, held to its documented answers. This test is in
% the formal syntax: it includes the module and the KL1-flavoured file `check.kl1` alike.
% `twice` holds two pairs for the key "k", which no predicate of mapkit builds: `get` gives
% both values, the least first, and `del` removes both. A failed check is sent on `bad`.
%
% events: done!"mapkit" ✓

include mapkit
include "check.kl1"

main = (∃mp:set(pair(string, int))) (∃twice:set(pair(string, int))) (∃v:int) (∃w:int)
  (∃n:set(pair(string, int))) (∃k:set(string)) (∃vs:list(int))
  (∃a1:set(val)) (∃a2:set(val)) (∃a3:set(val)) (∃a4:set(val)) (∃a5:set(val)) (∃a6:set(val))
  (∃a7:set(val)) (∃a8:set(val)) (∃a9:set(val)) (∃a10:set(val)) (∃a11:set(val))
  (∃a12:set(val)) (∃a13:set(val)) (∃a14:set(val)) (∃a15:set(val))
  once mapkit::of_list([pair("b", 2), pair("a", 1), pair("b", 3)], mp) .
  (twice = {pair("k", 2), pair("k", 1)}) .
  (a1 = all(m(n) : mapkit::of_list([pair("b", 2), pair("a", 1), pair("b", 3)], n))) .
  (a2 = all(i(v) : mapkit::get("b", mp, v))) .
  (a3 = all(i(v) : mapkit::get("c", mp, v))) .
  (a4 = all(i(v) : mapkit::get("k", twice, v))) .
  once mapkit::get("k", twice, w) .
  (a5 = all(yes : mapkit::has("a", mp))) .
  (a6 = all(yes : mapkit::has("c", mp))) .
  (a7 = all(m(n) : mapkit::put("a", 9, mp, n))) .
  (a8 = all(m(n) : mapkit::put("c", 0, mp, n))) .
  (a9 = all(m(n) : mapkit::del("a", mp, n))) .
  (a10 = all(m(n) : mapkit::del("z", mp, n))) .
  (a11 = all(m(n) : mapkit::del("k", twice, n))) .
  (a12 = all(ks(k) : mapkit::keys(mp, k))) .
  (a13 = all(l(vs) : mapkit::values(mp, vs))) .
  (a14 = all(l(vs) : mapkit::values({pair("a", 5), pair("b", 5)}, vs))) .
  (a15 = all(m(n) : mapkit::put_all([pair("b", 4), pair("c", 5), pair("c", 6)], mp, n))) .
  report("mapkit", [
    answers("of_list: a later pair replaces an earlier one", a1, {m({pair("a", 1), pair("b", 3)})}),
    answers("get", a2, {i(3)}),
    answers("get of an absent key", a3, {}),
    answers("get of a key with two pairs", a4, {i(1), i(2)}),
    first("get of a key with two pairs, first", i(w), i(1)),
    answers("has", a5, {yes}),
    answers("has of an absent key", a6, {}),
    answers("put replaces", a7, {m({pair("a", 9), pair("b", 3)})}),
    answers("put adds", a8, {m({pair("a", 1), pair("b", 3), pair("c", 0)})}),
    answers("del", a9, {m({pair("b", 3)})}),
    answers("del of an absent key", a10, {m({pair("a", 1), pair("b", 3)})}),
    answers("del of a key with two pairs", a11, {m({})}),
    answers("keys", a12, {ks({"a", "b"})}),
    answers("values", a13, {l([1, 3])}),
    answers("values of two keys with one value", a14, {l([5, 5])}),
    answers("put_all: each pair in turn, the later one stays", a15, {m({pair("a", 1), pair("b", 4), pair("c", 6)})})
  ]) . 0
