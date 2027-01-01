"""build.py <Part 1 set> <Part 2 set> <Lean excerpt with the planted errors> <key of Part 4> <judge> <output folder>: puts the package together. README.md says how the sets are made."""
import glob, hashlib, json, os, shutil, subprocess, sys

here = os.path.dirname(os.path.abspath(__file__)); root = os.path.join(here, "../..")
one, two, lean, key4, judge, out = map(os.path.abspath, sys.argv[1:])
assert not os.path.exists(out), "the output folder is there already"
copy = lambda a, *b: (os.makedirs(os.path.dirname(os.path.join(out, *b)), exist_ok=True), shutil.copy(a, os.path.join(out, *b)))
tree = lambda a, *b: shutil.copytree(a, os.path.join(out, *b), dirs_exist_ok=True)

tree(os.path.join(here, "model"), "model")
copy(os.path.join(root, "spec/foundation_specification.md"), "model", "spec.md")
tree(os.path.join(one, "cases"), "model", "part1", "cases")
tree(os.path.join(two, "cases"), "model", "part2", "cases")
tree(os.path.join(two, "examples"), "model", "part2", "examples")
copy(os.path.join(root, "conformance/coverage/units.tsv"), "model", "part3", "units.tsv")
tree(lean, "model", "part4", "lean"); copy(os.path.join(here, "lean-README.md"), "model", "part4", "lean", "README.md")

# Complete tests as examples, with what the specification itself says of them.
traces = {l.split("\t")[0]: json.loads(l.split("\t")[2]) for l in open(os.path.join(two, "cases.tsv"), encoding="utf-8")}
for name, unit, why in (("B2", "1.6:014", "the rows of a table are tried in canonical order, not in the order in which they are written"), ("B5", "3.5:007", "a failed search leaves no binding behind"), ("B1", "3.3:003", "a wait for a future that nobody can resolve ends the run with δ")):
    case = json.load(open(os.path.join(two, "cases", name + ".json"), encoding="utf-8"))
    path = os.path.join(out, "model/part3/examples", name + ".json"); os.makedirs(os.path.dirname(path), exist_ok=True)
    json.dump({"unit": unit, "because": f"{why} (§5.3, {name})", "program": case["program"], "inputs": case["inputs"], "expect": {"traces": traces[name]}}, open(path, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
program = json.load(open(os.path.join(one, "cases", "N1.json" if os.path.exists(os.path.join(one, "cases", "N1.json")) else "N01.json"), encoding="utf-8"))
json.dump({"unit": "2.5:001", "because": "the promise that the clause gets is never used, so (end) does not apply (§2.6, N1)", "program": program, "inputs": [], "expect": "reject"}, open(os.path.join(out, "model/part3/examples/N1.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)

tree(os.path.join(here, "control"), "control"); copy(os.path.join(here, "model/FORMAT.md"), "control", "part1", "FORMAT.md"); tree(os.path.join(one, "cases"), "control", "part1", "cases")
copy(os.path.join(here, "owner/evaluate.py"), "owner", "evaluate.py"); copy(os.path.join(here, "owner/README.md"), "README.md")
for s, p in ((one, "part1"), (two, "part2")):
    tree(os.path.join(s, "hidden"), "owner", "key", p, "hidden")
    for f in ("cases.tsv", "hidden.tsv"): copy(os.path.join(s, f), "owner", "key", p, f)
copy(key4, "owner", "key", "part4.tsv"); copy(judge, "owner", "bin", "streamlog-judge")
commit = subprocess.run(["git", "-C", root, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
open(os.path.join(out, "owner", "VERSION.txt"), "w").write(f"StreamLog 1.0.0-beta.26, or a later version; made while it was prepared, at commit {commit}\n")
sums = sorted(f"{hashlib.sha256(open(p, 'rb').read()).hexdigest()}  {os.path.relpath(p, out)}" for p in glob.glob(out + "/**", recursive=True) if os.path.isfile(p))
open(os.path.join(out, "owner", "SHA256SUMS"), "w").write("\n".join(sums) + "\n")
print(len(sums), "files; the key:", hashlib.sha256("\n".join(s for s in sums if "  owner/key/" in s).encode()).hexdigest())
