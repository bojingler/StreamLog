// The glue between a page and the WebAssembly module `streamlog.wasm` (built by
// `build.sh` from crates/streamlog-web). `StreamLog.instantiate(bytes)` gives (a promise
// of), and `StreamLog.instantiateSync(bytes)` gives, an object
// with one function, `call(op, src, input, options)`, where `op` is "check", "run" or
// "explore", and which returns `{ status, text }`: the exit status and the text of the same
// command of the command line. Options: `kl1` (the KL1-flavoured syntax), `trace`,
// `seed` (a random schedule, else round robin), `noValidate`, `limit` (the most steps of a
// run, the most states of an exploration).
//
// WebAssembly runs on the stack of the page's JavaScript engine, which is smaller than the
// one the command line gives a program's passes: a program nesting more than about a
// thousand levels (parentheses, or actions in a row) can exhaust it. `call` then makes a
// new instance, since the old one stopped in the middle, and reports status 70.
var StreamLog = (function () {
  "use strict";
  var OPS = { check: 0, run: 1, explore: 2 };

  // UTF-8 by hand where the platform has no TextEncoder (a JavaScript shell).
  function encode(text) {
    if (typeof TextEncoder !== "undefined") return new TextEncoder().encode(text);
    var bytes = [];
    for (var i = 0; i < text.length; i++) {
      var c = text.codePointAt(i);
      if (c > 0xffff) i++;
      if (c < 0x80) bytes.push(c);
      else if (c < 0x800) bytes.push(0xc0 | (c >> 6), 0x80 | (c & 63));
      else if (c < 0x10000) bytes.push(0xe0 | (c >> 12), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63));
      else bytes.push(0xf0 | (c >> 18), 0x80 | ((c >> 12) & 63), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63));
    }
    return new Uint8Array(bytes);
  }

  function decode(bytes) {
    if (typeof TextDecoder !== "undefined") return new TextDecoder().decode(bytes);
    var out = "";
    for (var i = 0; i < bytes.length; ) {
      var b = bytes[i], c, n;
      if (b < 0x80) { c = b; n = 1; }
      else if (b < 0xe0) { c = b & 31; n = 2; }
      else if (b < 0xf0) { c = b & 15; n = 3; }
      else { c = b & 7; n = 4; }
      for (var k = 1; k < n; k++) c = (c << 6) | (bytes[i + k] & 63);
      out += String.fromCodePoint(c);
      i += n;
    }
    return out;
  }

  function api(module) {
    {
      var ex = new WebAssembly.Instance(module, {}).exports;
      function put(text) {
        var b = encode(text);
        var p = ex.sl_alloc(b.length);
        new Uint8Array(ex.memory.buffer, p, b.length).set(b);
        return [p, b.length];
      }
      function call(op, src, input, options) {
        try {
          return attempt(op, src, input, options);
        } catch (e) {
          if (!(e instanceof RangeError) && !(e instanceof WebAssembly.RuntimeError)) throw e;
          ex = new WebAssembly.Instance(module, {}).exports;
          var why = e instanceof RangeError
            ? "the program nests too deeply for the stack of the browser (the command line allows 10,000 levels)"
            : "internal error: " + e.message;
          return { status: 70, text: "streamlog: " + why + "\n" };
        }
      }
      function attempt(op, src, input, options) {
        options = options || {};
        if (!(op in OPS)) throw new Error("unknown operation " + op);
        var s = put(src || "");
        var i = put(input || "");
        var flags = 0;
        if (options.kl1) flags |= 1;
        if (options.trace) flags |= 2;
        var random = options.seed !== undefined && options.seed !== null;
        if (random) flags |= 4;
        if (options.noValidate) flags |= 8;
        var n = ex.sl_call(OPS[op], s[0], s[1], i[0], i[1], flags,
          random ? options.seed >>> 0 : 0, (options.limit || 0) >>> 0);
        var text = decode(new Uint8Array(ex.memory.buffer, ex.sl_result(), n));
        var status = ex.sl_status();
        ex.sl_free(s[0], s[1]);
        ex.sl_free(i[0], i[1]);
        return { status: status, text: text };
      }
      return { call: call };
    }
  }

  function instantiate(bytes) {
    return WebAssembly.compile(bytes).then(api);
  }

  function instantiateSync(bytes) {
    return api(new WebAssembly.Module(bytes));
  }

  return { instantiate: instantiate, instantiateSync: instantiateSync };
})();
