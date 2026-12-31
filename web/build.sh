#!/bin/sh
# Builds `web/streamlog.wasm`, the front end, the checker and the reference machine for the
# page in this directory (docs/guides/running.md, "In the browser"). Needs the Rust target
# wasm32-unknown-unknown: `rustup target add wasm32-unknown-unknown`.
set -e
cd "$(dirname "$0")/.."
# A pass over a program recurses once per level of its nesting; WebAssembly gives the
# stack a fixed size, so it gets room for the 10,000 levels a program may have.
RUSTFLAGS="-C link-arg=-zstack-size=67108864" \
  cargo build --release --locked --target wasm32-unknown-unknown -p streamlog-web
cp target/wasm32-unknown-unknown/release/streamlog_web.wasm web/streamlog.wasm
ls -l web/streamlog.wasm
