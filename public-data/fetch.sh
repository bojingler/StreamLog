#!/bin/sh
# Fetches the public data sets that the programs of this directory read, into cache/, and
# converts them to the tab-separated files the programs declare (README.md). Every file is
# pinned to a release and checked against its SHA-256 before it is used; a file whose sum
# differs is removed and the script stops. Nothing here is committed: see README.md for the
# sources and their licences.
#
#   sh public-data/fetch.sh            # all data sets
#   sh public-data/fetch.sh schemaorg  # one of them: schemaorg, rust
set -eu

here=$(cd "$(dirname "$0")" && pwd)
cache="$here/cache"
tools="$here/../examples/knowledge/tools"
mkdir -p "$cache"

sha256() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi
}

# fetch <url> <file in cache> <sha256>
fetch() {
    target="$cache/$2"
    if [ -f "$target" ] && [ "$(sha256 "$target")" = "$3" ]; then
        echo "have   $2"
        return
    fi
    echo "fetch  $1"
    curl -sSL --fail --max-time 600 -A "streamlog-public-data" -o "$target.part" "$1"
    sum=$(sha256 "$target.part")
    if [ "$sum" != "$3" ]; then
        rm -f "$target.part"
        echo "error: $2 has SHA-256 $sum, expected $3; nothing was kept" >&2
        exit 1
    fi
    mv "$target.part" "$target"
}

schemaorg() {
    # schema.org 30.1 (CC BY-SA 3.0): the vocabulary as N-Triples.
    fetch https://schema.org/version/30.1/schemaorg-current-https.nt schemaorg-30.1.nt \
        57bc0f0b338537f733f5e88bec2e2e13621c2fbebedae3a989c0c038a7b1fbe9
    python3 -I "$tools/triples.py" "$cache/schemaorg-30.1.nt" > "$cache/schemaorg.tsv"
    echo "wrote  cache/schemaorg.tsv ($(grep -vc '^#' "$cache/schemaorg.tsv") triples)"
}

rust() {
    # RustSec's advisories in OSV form at a pinned commit (CC0 1.0; those marked CC-BY-4.0
    # need attribution, see README.md), and the Cargo.lock of ripgrep 13.0.0 (MIT/Unlicense).
    fetch https://codeload.github.com/rustsec/advisory-db/tar.gz/389694712fe9ac785f4af44a0f87da5dd830b82e \
        rustsec-advisory-db-osv-3896947.tar.gz \
        2d941d75dd0f4e2ee8277813ee1c5dc0e9755ae1459eaee33dbc26b3403ee130
    fetch https://raw.githubusercontent.com/BurntSushi/ripgrep/13.0.0/Cargo.lock ripgrep-13.0.0.Cargo.lock \
        d1caa7b3f0582a545d2fcf09013b435218cd3609935ef4b1a34310f23b6e4742
    rm -rf "$cache/rustsec"
    mkdir -p "$cache/rustsec"
    tar -xzf "$cache/rustsec-advisory-db-osv-3896947.tar.gz" -C "$cache/rustsec" --strip-components 1
    python3 -I "$here/rust-to-tsv.py" "$cache/rustsec/crates" "$cache/ripgrep-13.0.0.Cargo.lock" "$cache/vulnerable-rust"
}

case "${1:-all}" in
    schemaorg) schemaorg ;;
    rust) rust ;;
    all) schemaorg; rust ;;
    *) echo "usage: fetch.sh [schemaorg | rust | all]" >&2; exit 64 ;;
esac
