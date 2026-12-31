#!/bin/bash
# setup.sh <folder> [<streamlog>]: fetches Soufflé and the facts (checked by SHA256SUMS), lays out the questions, translates and compiles the rules.
# Needs curl, dpkg-deb, python3, g++ with OpenMP, zlib. What lies in <folder>/fetched with the right sum is not fetched again.
set -eu
here=$(cd "$(dirname "$0")" && pwd); streamlog=$(realpath "${2:-$(command -v streamlog)}"); mkdir -p "$1"; cd "$1"; root=$PWD; cxx=${CXX:-/usr/bin/g++}; jobs=${JOBS:-8}
mkdir -p fetched work prog bin out profiles; [ "$streamlog" -ef bin/streamlog ] || cp "$streamlog" bin/streamlog
hf=https://huggingface.co/datasets/NemoYuu/flowlog_benchmark/resolve/main/dataset/csv; sf=https://github.com/souffle-lang/souffle/releases/download/2.5; raw=https://raw.githubusercontent.com/souffle-lang/souffle/2.5
where() { case $1 in *.deb) echo "$sf/$1";; *.zip) echo "$hf/$1";; *) echo "$raw/$1";; esac; }
while read -r sum file; do
  if [ "$(sha256sum "fetched/$file" 2>/dev/null | cut -d' ' -f1)" != "$sum" ]; then curl -sSfL --create-dirs -o "fetched/$file" "$(where "$file")"; echo "$sum  fetched/$file" | sha256sum -c --quiet; fi
done < "$here/SHA256SUMS"
[ -x souffle/usr/bin/souffle ] || dpkg-deb -x fetched/*.deb souffle
unpack() { [ -d "facts/$1" ] || python3 -I -m zipfile -e "fetched/$2.zip" facts; mkdir -p "work/$3"; ln -sf "$root/facts/$1/"* "work/$3/"; }
for s in httpd postgresql linux; do unpack cspa-$s cspa-$s cspa/$s; done; unpack galen galen galen/one
for n in 5 10 20; do unpack G${n}K-0.001 G${n}K-0.001 closure/${n}K; mkdir -p work/samegen/${n}K; ln -sf "$root/facts/G${n}K-0.001/"* work/samegen/${n}K/; done
for q in hmmer lubm; do mkdir -p work/$q/one; ln -sf "$root/fetched/tests/example/$q/facts/"* work/$q/one/; done
index=${INDEX:-/var/lib/apt/lists/archive.ubuntu.com_ubuntu_dists_resolute}; arch=${ARCH:-binary-amd64v3}
if [ ! -d work/packages/all ] && ls "$index"_main_"$arch"_Packages > /dev/null 2>&1; then
  python3 -I "$here/packages.py" work/packages/main "$index"_main_"$arch"_Packages
  python3 -I "$here/packages.py" work/packages/universe "$index"_{main,universe}_"$arch"_Packages
  python3 -I "$here/packages.py" work/packages/all "$index"_{main,restricted,universe,multiverse}_"$arch"_Packages "$index"-updates_{main,restricted,universe,multiverse}_"$arch"_Packages
fi
flags="-std=c++17 -O3 -march=native -fopenmp -w -DRAM_DOMAIN_SIZE=32 -DUSE_LIBZ -I souffle/usr/include"; tool=souffle/usr/bin/souffle
question() {
  q=$1; small=$2
  if [ -e "$here/$q.dl" ]; then cp "$here/$q.dl" prog/$q.dl; else sed -E 's/^\.output +([A-Za-z]+) *\(\)/.printsize \1/' "fetched/tests/example/$q/$q.dl" > prog/$q.dl; fi
  for d in work/$q/*/; do python3 -I "$here/../../tools/from-souffle.py" prog/$q.dl --facts "$d" --out "$d" > /dev/null; done
  # without -j Soufflé writes a program that runs on one thread, whatever it is told later
  $tool --no-preprocessor -j 8 -g prog/$q.cpp prog/$q.dl; begin=$(date +%s.%N); $cxx $flags prog/$q.cpp -o bin/$q -lz -ldl; echo "$q compiled in $(echo "$(date +%s.%N) - $begin" | bc | cut -c1-5) s"
  # the profile for the automatic schedule: the smallest input, for cspa and galen a part of it
  $tool --no-preprocessor -F $small -D out -p profiles/$q --emit-statistics -j 4 prog/$q.dl > /dev/null
  $tool --no-preprocessor -j 8 --auto-schedule=profiles/$q -g prog/$q-auto.cpp prog/$q.dl; $cxx $flags prog/$q-auto.cpp -o bin/$q-auto -lz -ldl
}
mkdir -p small/cspa small/galen
for f in Assign Dereference; do awk -F, '$1 < 60000 && $2 < 60000' work/cspa/httpd/$f.csv > small/cspa/$f.csv; done
for f in P Q C; do awk 'NR % 3 == 0' work/galen/one/$f.csv > small/galen/$f.csv; done; cp work/galen/one/{R,S,U}.csv small/galen/
for x in cspa=small/cspa galen=small/galen closure=work/closure/5K samegen=work/samegen/5K hmmer=work/hmmer/one lubm=work/lubm/one packages=work/packages/main; do
  [ -d "${x#*=}" ] || continue
  while [ "$(jobs -rp | wc -l)" -ge "$jobs" ]; do sleep 1; done; question "${x%%=*}" "${x#*=}" & done; wait
for x in cspa galen closure samegen hmmer lubm packages; do [ -d work/$x ] || continue; for b in $x $x-auto; do [ -x bin/$b ] || { echo "bin/$b is missing"; exit 1; }; grep -q PARALLEL_START prog/$b.cpp || echo "note: $b has nothing that runs in parallel"; done; ls work/$x/*/$x.kl1 > /dev/null; done
{ $tool --version | sed -n 2p; $cxx --version | head -1; bin/streamlog --version | head -1; lscpu | grep 'Model name'; uname -r; sha256sum bin/*; } > machine.txt; cat machine.txt
