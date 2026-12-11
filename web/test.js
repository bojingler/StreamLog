// A headless test of streamlog.wasm through streamlog.js: `node web/test.js`, or from this
// directory with JavaScriptCore's shell, `jsc test.js` (macOS). Prints "ok" and the number
// of cases, or the first that failed, and then exits with status 1.
var bytes, say;
if (typeof process !== "undefined" && process.versions && process.versions.node) {
  var fs = require("fs"), path = require("path");
  require("vm").runInThisContext(fs.readFileSync(path.join(__dirname, "streamlog.js"), "utf8"));
  bytes = fs.readFileSync(path.join(__dirname, "streamlog.wasm"));
  say = function (line) {
    console.log(line);
    if (line.indexOf("ok") !== 0) process.exitCode = 1;
  };
} else {
  load("streamlog.js");
  bytes = readFile("streamlog.wasm", "binary");
  say = print;
}
var failed = null, passed = 0;
function expect(what, got, status, contains) {
  if (failed) return;
  if (got.status !== status || got.text.indexOf(contains) < 0) {
    failed = what + ": status " + got.status + ", text:\n" + got.text;
  } else {
    passed++;
  }
}
(function (sl) {
  var hello = "ext out : ch(int)\nmain = out⟨1⟩ . out⟨1 + 1⟩ . 0\n";
  expect("check", sl.call("check", hello, ""), 0, "program.sl: well-formed and well-typed");
  expect("run", sl.call("run", hello, "", { trace: true }), 0, "out!1\nout!2\n✓\n");
  var bad = ":- ext out : ch(int).\n:- proc p(+int).\np(N) :- out ! N, out ! Y.\nmain :- p(1).\n";
  expect("rejection", sl.call("check", bad, "", { kl1: true }), 65, "program.kl1:3:18: clause of p");
  var echo = "ext inp : ch(int), out : ch(int)\nmain = inp(x) . out⟨x⟩ . 0\n";
  expect("input", sl.call("run", echo, "inp?7\n"), 0, "out!7\n");
  expect("end of input", sl.call("run", echo, ""), 4, "terminated at the end of input");
  var race = "ext out : ch(int)\nmain = out⟨1⟩ . 0 | out⟨2⟩ . 0\n";
  expect("explore", sl.call("explore", race, ""), 0, "  out!2 out!1 ✓\n");
  expect("random", sl.call("run", race, "", { seed: 7 }), 0, "out!");
  var lib = ":- include(listkit).\n:- ext out : ch(int).\nmain :- once listkit::sum([1, 2, 3], S), out ! S.\n";
  expect("library", sl.call("run", lib, "", { kl1: true }), 0, "out!6\n");
  var nested = function (n) {
    return "ext out : ch(int)\nmain = " + "(".repeat(n) + "out⟨1⟩ . 0" + ")".repeat(n) + "\n";
  };
  expect("nesting", sl.call("run", nested(300), ""), 0, "out!1\n");
  expect("too deep", sl.call("run", nested(5000), ""), 70, "nests too deeply");
  expect("after a trap", sl.call("run", hello, ""), 0, "out!1\nout!2\n");
  say(failed ? "FAILED " + failed : "ok " + passed + " cases");
})(StreamLog.instantiateSync(bytes));
