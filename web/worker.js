// Runs the WebAssembly module off the page's thread, so that a long run or exploration
// does not freeze the page; the page stops one by ending the worker and starting another.
// Messages in: { id, op, src, input, options }; out: { ready } once, then { id, status, text }.
importScripts("streamlog.js");

var api = null;
var ready = fetch("streamlog.wasm")
  .then(function (r) {
    if (!r.ok) throw new Error("streamlog.wasm: " + r.status + " " + r.statusText);
    return r.arrayBuffer();
  })
  .then(function (bytes) { return StreamLog.instantiate(bytes); })
  .then(function (a) { api = a; postMessage({ ready: true }); })
  .catch(function (e) { postMessage({ ready: false, text: String(e) }); });

onmessage = function (e) {
  var m = e.data;
  ready.then(function () {
    var r = api ? api.call(m.op, m.src, m.input, m.options)
                : { status: 70, text: "streamlog: the module did not load\n" };
    postMessage({ id: m.id, status: r.status, text: r.text });
  });
};
