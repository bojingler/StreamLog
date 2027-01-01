"""judge.py <folder of the set> <name>=<check.py>...: runs the implementations over the hidden programs and the required cases, and counts as RULES.md says."""
import collections, itertools, os, subprocess, sys, time

root, tools = sys.argv[1], dict(a.split("=", 1) for a in sys.argv[2:])


def verdicts(tool, folder):
    files = sorted(os.path.join(folder, f) for f in os.listdir(folder))
    got = {}
    for i in range(0, len(files), 50):
        part = files[i:i + 50]
        try:
            out = subprocess.run([sys.executable, "-I", tool, *part], capture_output=True, text=True, timeout=300).stdout
        except subprocess.TimeoutExpired:
            out = ""
        for line in out.splitlines():
            cells = line.split("\t")
            if len(cells) >= 2:
                got[cells[0]] = cells[1], "\t".join(cells[2:])
    return {os.path.basename(f)[:-5]: got.get(os.path.basename(f)[:-5], ("none", "")) for f in files}


cases = dict(l.rstrip("\n").split("\t")[:2] for l in open(f"{root}/cases.tsv"))
ours = {l.split("\t")[0]: l.rstrip("\n").split("\t")[1:] for l in open(f"{root}/hidden.tsv")}
got = {}
for name, tool in tools.items():
    begin = time.time()
    required, got[name] = verdicts(tool, f"{root}/cases"), verdicts(tool, f"{root}/hidden")
    wrong = [n for n, v in cases.items() if required[n][0] != v]
    print(f"{name}: {len(cases) - len(wrong)} of {len(cases)} required cases {wrong}; {time.time() - begin:.0f} s; no verdict for {sum(v[0] == 'none' for v in got[name].values())}")
alike = sum(len({got[n][h][0] for n in got}) == 1 for h in ours)
print(f"all {len(got)} new ones agree on {alike} of {len(ours)}")
for a, b in itertools.combinations(got, 2):
    print(f"  {a} and {b}: {sum(got[a][h][0] == got[b][h][0] for h in ours)}")
for a in got:
    both = collections.Counter((ours[h][0], got[a][h][0]) for h in ours)
    print(f"  {a} and ours: {sum(n for (x, y), n in both.items() if x == y)}; ours accepts and it rejects {both['accept', 'reject']}, ours rejects and it accepts {both['reject', 'accept']}")
with open(f"{root}/disputed.tsv", "w") as f:
    for h in sorted(ours):
        row = [ours[h][0]] + [got[n][h][0] for n in got]
        if len(set(row)) > 1:
            f.write("\t".join([h, *row, ours[h][1], *(got[n][h][1] for n in got)]) + "\n")
print("disputed:", sum(1 for _ in open(f"{root}/disputed.tsv")))
