# Public data sets

Programs of release 0.3 (ROADMAP, *0.3 — Knowledge at scale*) on public data. The data
is not part of the repository: `sh public-data/fetch.sh` fetches each set at a pinned
release, checks its SHA-256 and converts it into `cache/` (ignored by git), and the
programs here read it from there. The test `cargo test -p streamlog --test public_data`
runs each program whose data has been fetched and says which it skipped.

Small sets whose licence allows it are committed with the examples instead
(`examples/knowledge/data/`, with `NOTICE.md`): the FOAF vocabulary (CC BY 1.0).

| Program | Data | Source | Licence |
| --- | --- | --- | --- |
| [`rdfs-schemaorg.kl1`](rdfs-schemaorg.kl1) | the schema.org vocabulary, release 30.1, 11,469 triples between IRIs | <https://schema.org/version/30.1/schemaorg-current-https.nt> | Creative Commons Attribution-ShareAlike 3.0, as the schema.org terms of service state (<https://schema.org/docs/terms.html>) |
| [`vulnerable-rust.kl1`](vulnerable-rust.kl1) | RustSec's advisories (1,082 vulnerabilities with 1,489 version ranges) against the `Cargo.lock` of ripgrep 13.0.0 (66 packages) | <https://github.com/rustsec/advisory-db>, branch `osv` at commit `389694712fe9ac785f4af44a0f87da5dd830b82e`; <https://raw.githubusercontent.com/BurntSushi/ripgrep/13.0.0/Cargo.lock> | the advisories CC0 1.0, except 32 marked CC-BY-4.0, which require attribution to their sources; ripgrep MIT or Unlicense |
| [`points-to-doop.kl1`](points-to-doop.kl1) | the facts Doop generates from the classes of antlr 2.7.2 (DaCapo 2006): 18 relations, 111,000 rows | generated, see *Points-to facts from Doop* below | antlr 2.x is in the public domain; Doop is under the Universal Permissive License 1.0; the facts are not committed all the same |

A comparison with the Datalog engine Soufflé, with facts of its own, is in [`souffle/`](souffle/README.md).

The licence of every set was read from its source before the set was used. A set under a
share-alike licence is not committed, since its terms would then extend to the files made
from it; fetching it leaves those terms with the copy on your machine.

Conversion: `examples/knowledge/tools/triples.py` (Python 3, standard library) keeps the
triples whose subject and object are IRIs and writes them tab-separated, the IRIs of
well-known namespaces with their prefixes (`schema:Hospital`).

## Points-to facts from Doop

Doop (<https://github.com/plast-lab/doop>, UPL 1.0) generates the facts of a points-to
analysis from Java bytecode with Soot: one tab-separated `.facts` file per relation. There
are no ready-made facts to download, so they are generated, and that takes a JDK and Gradle,
which the project otherwise does not need. They were installed for this, used and removed
again (2026-12-15, Apple M4 Max, macOS 27.2); the steps below reproduce the facts. The run
takes about a minute to build Doop and seven seconds to generate the facts.

**What is used, pinned:**

| What | Version | Where |
| --- | --- | --- |
| JDK | OpenJDK 17.0.21.1 (Homebrew `openjdk@17`) | Doop needs Java 17 or later |
| Gradle | 9.9.4 (Homebrew `gradle`, which brings its own `openjdk`) | Doop's wrapper pins 9.3.1; 9.9.4 builds it |
| Doop | commit `e80e18ad551d93212cf21a5a412c0fe8fbf6b6bd` (2026-12-11) | `git clone --depth 1 https://github.com/plast-lab/doop.git` |
| antlr | `antlr.jar`, SHA-256 `98a6d7072211cd0b6df85eb84b5bb8b54ab67d9caceafdd1e65d8ad20216bfff` | <https://raw.githubusercontent.com/plast-lab/doop-benchmarks/main/dacapo-2006/antlr.jar> |
| its dependencies | `antlr-deps.jar`, SHA-256 `733f8811cecd0742948911c34d5cf14caa1f97a200865fde3b2b621569a4957c` | the same directory |

Only these two files of `doop-benchmarks` are fetched (the repository is 3.4 GB). Its
`JREs/` directory holds Oracle platform jars; they are not used: the platform is made from
the OpenJDK just installed.

**Steps** (in a directory of their own; `$W` stands for it):

```sh
# 1. The tools. Record what Homebrew has, to remove exactly what this adds afterwards.
brew list --formula -1 > $W/brew-before.txt
brew install openjdk@17 gradle
brew list --formula -1 | comm -13 $W/brew-before.txt - > $W/brew-added.txt
export JAVA_HOME=/opt/homebrew/opt/openjdk@17/libexec/openjdk.jdk/Contents/Home

# 2. Doop, built with Gradle; its caches in $W, not in ~/.gradle, and no daemon left behind.
#    Gradle is told to prefer IPv4: without it the build could not reach Maven Central here.
git clone --depth 1 https://github.com/plast-lab/doop.git $W/doop
cd $W/doop && git checkout e80e18ad551d93212cf21a5a412c0fe8fbf6b6bd
GRADLE_USER_HOME=$W/gradle-home GRADLE_OPTS=-Djava.net.preferIPv4Stack=true \
  gradle -q --no-daemon "-Dorg.gradle.jvmargs=-Djava.net.preferIPv4Stack=true -Xmx4g" :installDist

# 3. A platform jar from the JDK's modules, where Doop looks for java_17
#    (what doop-benchmarks/JREs/generate-platform-jar.sh does).
mkdir -p $W/platform-classes $W/platforms/JREs/jre1.17/lib && cd $W/platform-classes
for m in $JAVA_HOME/jmods/*.jmod; do $JAVA_HOME/bin/jmod extract --dir . $m; done
$JAVA_HOME/bin/jar -cf $W/platforms/JREs/jre1.17/lib/rt.jar -C classes .

# 4. The facts of antlr's own classes. --open-programs disabled: without a main class Doop
#    would add its open-program rules, which macOS's cpp (clang) cannot preprocess; facts
#    need no rules.
cd $W/doop
DOOP_HOME=$W/doop DOOP_PLATFORMS_LIB=$W/platforms build/install/doop/bin/doop \
  -i antlr.jar -l antlr-deps.jar --platform java_17 --open-programs disabled \
  --facts-only --Xfacts-subset APP --id antlr-app
# -> $W/doop/out/antlr-app/database/*.facts (144 relations, 85 MB)

# 5. The tables of points-to-doop.kl1, 18 relations, 19 MB.
sh public-data/doop-to-tsv.sh $W/doop/out/antlr-app/database public-data/cache/points-to-antlr

# 6. Remove the tools, their caches, and everything in $W.
brew uninstall $(cat $W/brew-added.txt)
rm -rf $W ~/.gradle
```

**The analysis.** [`points-to-doop.kl1`](points-to-doop.kl1) is context-insensitive and
builds its call graph as it goes: 23,779 points-to pairs and 9,659 call edges, in one second
on `cores` (the whole run, reading 19 MB of tables included), the same on the reference
device `cpu` and on `metal`. Dispatch finds the method a type declares, or else the one its
superclass dispatches to, with a negated call (specification v0.12, since 0.2.30): a
subclass's method hides its superclass's. Before 0.2.30 a call also reached the overridden
methods, which gave 24,340 pairs and 10,233 edges. The facts cover antlr's own classes, and
calls into the platform library are not followed.

## Vulnerable Rust packages

`sh public-data/fetch.sh rust` fetches RustSec's advisory database in OSV form at a pinned
commit of its `osv` branch, and the `Cargo.lock` of ripgrep 13.0.0 (2021, as released), and
[`rust-to-tsv.py`](rust-to-tsv.py) (Python 3, standard library) turns them into the tables
of [`vulnerable-rust.kl1`](vulnerable-rust.kl1): the packages of the lockfile with their
versions as three numbers, their dependencies, the workspace members, and each affected
range of every advisory (withdrawn and informational advisories left out). The program
compares versions as (major, minor, patch) with the order tests, in rules whose meaning is
`ext(p)`, and finds what reaches ripgrep: `regex` 1.5.4 (RUSTSEC-2022-0013, fixed in 1.5.5),
`thread_local` 1.1.3 (RUSTSEC-2022-0006, fixed in 1.1.4) and `serde_json` 1.0.64
(RUSTSEC-2026-0650, fixed in 1.0.157); all ten members of the workspace reach one of them.
The licence of each advisory is in `cache/vulnerable-rust/advisory.tsv`; RustSec's licence
is in `LICENSE.txt` of its repository.
