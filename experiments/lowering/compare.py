"""compare.py <folder> <our verdicts> <name>=<check.py>...: where the verdicts on altered programs differ, by the reasons given."""
import collections, os, re, subprocess, sys

folder, ours, tools = sys.argv[1], sys.argv[2], dict(a.split("=", 1) for a in sys.argv[3:])
files = sorted(os.path.join(folder, f) for f in os.listdir(folder))
got = {}
for name, tool in tools.items():
    for i in range(0, len(files), 200):
        for line in subprocess.run([sys.executable, "-I", tool, *files[i:i + 200]], capture_output=True, text=True).stdout.splitlines():
            n, v, *why = line.split("\t")
            got.setdefault(n, {})[name] = v, " ".join(why)
short = lambda s: re.sub(r"[`'\"][^`'\"]*[`'\"]", "…", s)[:110]
count, kinds = collections.Counter(), collections.defaultdict(list)
for line in open(ours):
    n, core, text, w1, w2 = line.rstrip("\n").split("\t")
    g = got.get(n, {})
    vs = [g.get(t, ("none", ""))[0] for t in tools]
    count["three alike" if len(set(vs)) == 1 else "three differ"] += 1
    count["accepted by all three"] += vs == ["accept"] * len(vs)
    count["ours (front end and checker) like all three" if set(vs) == {text} else "ours differs from one of them"] += 1
    if set(vs) != {text} or core != text:
        why = next((short(g[t][1]) for t in tools if g.get(t, ("accept",))[0] == "reject"), "")
        kinds[(" ".join(vs), core, text, why, short(w2))].append(n)
print(dict(count))
for k, ns in sorted(kinds.items(), key=lambda x: -len(x[1]))[:int(os.environ.get("SHOW", 40))]:
    print(len(ns), ns[0], "|", " | ".join(k))
