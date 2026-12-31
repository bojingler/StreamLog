# In the browser

[`web/`](../../web/) is a page that checks a program, runs it on the reference machine and
explores its interleavings with nothing installed: the front end, the checker and the
reference machine built for WebAssembly (`crates/streamlog-web`). It shows the text and the
exit status that `check`, `ref run` and `ref explore` would, reads input lines as `run`
does, and comes with a few examples. It runs in a worker, so a long run does not freeze
the page, and *Stop* ends it. The parallel runtime and the devices are not in it, since
they need threads and a GPU; a program may include the standard library but no other
file. A browser's stack is smaller than the command line's, so a program nested more
than about a thousand levels deep is refused there (status 70) and not on the command
line.

```
rustup target add wasm32-unknown-unknown
sh web/build.sh                              # web/streamlog.wasm, about 2 MB
python3 -m http.server --directory web 8000  # then open http://localhost:8000
```

The page needs a server, even a local one: a browser starts no worker from a file.
`node web/test.js` (or `jsc test.js` in `web/` on macOS) tests the module, and
`sh web/selftest.sh` tests the page in a headless Chrome. CI builds and tests it on Linux,
and the release workflow packs it. **It is online** at <https://bojingler.github.io/StreamLog/>,
so the first hour needs no installation at all: `.github/workflows/pages.yml` publishes the
web package of a release, checked against its `.sha256`, on GitHub Pages. It is the page of the
latest release.
