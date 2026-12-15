#!/usr/bin/env python3
"""The tables of public-data/vulnerable-rust.kl1, from RustSec's advisories in OSV form and
a Cargo.lock (public-data/README.md, *Vulnerable Rust packages*).

    python3 -I rust-to-tsv.py <advisory-db crates directory> <Cargo.lock> <output directory>

Writes, tab-separated:
  version.tsv   package id (name@version), name, major, minor, patch
  depends.tsv   package id, the id of a package it depends on
  member.tsv    package id of a workspace member (a package without a source)
  range.tsv     range id, advisory id, crate, introduced major/minor/patch, fixed major/minor/patch
  advisory.tsv  advisory id, its licence (CC0-1.0, or CC-BY-4.0 for those that need attribution)

A version is its first three numbers; a pre-release suffix is dropped (0.0.0-0 is 0.0.0). A
range without a fixed version ends at 1000000000.0.0; `last_affected` x.y.z ends at x.y.(z+1).
Withdrawn advisories and informational ones (unmaintained, unsound, notices) are left out:
the program asks about vulnerabilities. Standard library only.
"""

import json
import os
import re
import sys
import tomllib

END = (1000000000, 0, 0)


def semver(text):
    m = re.match(r"^(\d+)\.(\d+)\.(\d+)", text)
    return tuple(int(g) for g in m.groups()) if m else None


def main():
    if len(sys.argv) != 4:
        sys.exit("usage: rust-to-tsv.py <advisory-db crates directory> <Cargo.lock> <output directory>")
    crates, lock, out = sys.argv[1:]
    os.makedirs(out, exist_ok=True)

    # The lockfile: every package, its dependencies, the workspace members.
    with open(lock, "rb") as f:
        packages = tomllib.load(f)["package"]
    by_name = {}
    for p in packages:
        by_name.setdefault(p["name"], []).append(p["version"])
    versions, depends, members = [], [], []
    for p in packages:
        pid = f"{p['name']}@{p['version']}"
        v = semver(p["version"])
        if v is None:
            continue
        versions.append((pid, p["name"], *v))
        if "source" not in p:
            members.append((pid,))
        for d in p.get("dependencies", []):
            parts = d.split(" ")
            name = parts[0]
            version = parts[1] if len(parts) > 1 else (by_name.get(name) or [None])[0]
            if version is not None:
                depends.append((pid, f"{name}@{version}"))

    # The advisories: a row per affected range of a crate.
    ranges, advisories = [], []
    for file in sorted(os.listdir(crates)):
        if not file.endswith(".json"):
            continue
        with open(os.path.join(crates, file), encoding="utf-8") as f:
            a = json.load(f)
        if a.get("withdrawn"):
            continue
        licence = (a.get("database_specific") or {}).get("license", "CC0-1.0")
        kept = False
        for k, aff in enumerate(a.get("affected", [])):
            pkg = aff.get("package", {})
            if pkg.get("ecosystem") != "crates.io":
                continue
            if (aff.get("database_specific") or {}).get("informational"):
                continue
            for r, rng in enumerate(aff.get("ranges", [])):
                if rng.get("type") != "SEMVER":
                    continue
                start = None
                for e, event in enumerate(rng.get("events", [])):
                    if "introduced" in event:
                        start = semver(event["introduced"])
                        continue
                    if start is None:
                        continue
                    if "fixed" in event:
                        end = semver(event["fixed"])
                    elif "last_affected" in event:
                        last = semver(event["last_affected"])
                        end = None if last is None else (last[0], last[1], last[2] + 1)
                    else:
                        continue
                    if end is not None:
                        ranges.append((f"{a['id']}#{k}.{r}.{e}", a["id"], pkg["name"], *start, *end))
                        kept = True
                    start = None
                if start is not None:
                    ranges.append((f"{a['id']}#{k}.{r}.end", a["id"], pkg["name"], *start, *END))
                    kept = True
        if kept:
            advisories.append((a["id"], licence))

    def write(name, rows):
        with open(os.path.join(out, name), "w", encoding="utf-8") as f:
            for row in sorted(set(rows)):
                f.write("\t".join(str(c) for c in row) + "\n")
        print(f"{name}: {len(set(rows))} rows")

    write("version.tsv", versions)
    write("depends.tsv", depends)
    write("member.tsv", members)
    write("range.tsv", ranges)
    write("advisory.tsv", advisories)


if __name__ == "__main__":
    main()
