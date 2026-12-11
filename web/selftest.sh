#!/bin/sh
# Runs web/selftest.html in a headless Chrome against a local server and prints its
# verdict. Needs python3 and Google Chrome; build the module first (build.sh).
set -e
cd "$(dirname "$0")"
chrome="${CHROME:-/Applications/Google Chrome.app/Contents/MacOS/Google Chrome}"
port="${PORT:-8766}"
tmp=$(mktemp -d)
python3 -m http.server "$port" --bind 127.0.0.1 > "$tmp/server.log" 2>&1 &
server=$!
"$chrome" --headless=new --disable-gpu --no-first-run --user-data-dir="$tmp/profile" \
  --remote-debugging-port=0 "http://127.0.0.1:$port/selftest.html" > /dev/null 2>&1 &
browser=$!
verdict=""
for _ in $(seq 1 120); do
  verdict=$(sed -n 's/.*"GET \/report?\([^ ]*\) HTTP.*/\1/p' "$tmp/server.log" | tail -1)
  [ -n "$verdict" ] && break
  perl -e 'select(undef, undef, undef, 0.5)'
done
kill "$browser" "$server" 2> /dev/null || true
wait "$browser" "$server" 2> /dev/null || true
rm -rf "$tmp"
verdict=$(python3 -c 'import sys, urllib.parse; print(urllib.parse.unquote(sys.argv[1]))' "$verdict")
echo "${verdict:-no verdict within 60 s}"
case "$verdict" in ok*) exit 0 ;; *) exit 1 ;; esac
