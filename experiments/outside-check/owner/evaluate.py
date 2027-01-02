"""evaluate.py <folder in which the model worked> [<name for the report>]: compares what the model wrote with the key, and writes `report-<name>.md` and the disputed cases beside itself.

Nothing is counted as a fault of anybody here. Where two sides differ, the text of the specification decides, and somebody has to read it.
"""
import ast, collections, concurrent.futures, csv, json, os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
KEY = os.path.join(HERE, "key")
ALLOWED = set("json sys re fractions math itertools functools collections heapq bisect copy dataclasses enum typing operator string time os __future__ abc decimal threading".split())
FORBIDDEN = {"eval", "exec", "compile", "__import__", "input", "breakpoint"}


def objections(path):
    """Why we do not run a program of the model: it reaches for more than it needs. This is against carelessness; it is no protection against malice."""
    try:
        tree = ast.parse(open(path, encoding="utf-8").read())
    except (OSError, SyntaxError) as e:
        return [str(e)]
    out = []
    for n in ast.walk(tree):
        names = [a.name for a in n.names] if isinstance(n, ast.Import) else [n.module or ""] if isinstance(n, ast.ImportFrom) else []
        out += [f"line {n.lineno}: imports `{m}`" for m in names if m.split(".")[0] not in ALLOWED]
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in FORBIDDEN:
            out.append(f"line {n.lineno}: calls `{n.func.id}`")
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "open":
            mode = n.args[1] if len(n.args) > 1 else next((k.value for k in n.keywords if k.arg == "mode"), None)
            if mode is not None and not (isinstance(mode, ast.Constant) and set(str(mode.value)) <= set("rbt")):
                out.append(f"line {n.lineno}: opens a file to write")
        if isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name) and n.value.id == "os" and n.attr not in ("path", "sep", "environ"):
            out.append(f"line {n.lineno}: uses `os.{n.attr}`")
    return out


def call(tool, files, seconds):
    """What the program prints for the files, run in an empty folder."""
    with tempfile.TemporaryDirectory() as empty:
        try:
            return subprocess.run([sys.executable, "-I", tool, *files], capture_output=True, text=True, timeout=seconds, cwd=empty, encoding="utf-8", env={"PYTHONIOENCODING": "utf-8", "PYTHONUTF8": "1"}).stdout
        except subprocess.TimeoutExpired:
            return ""


def rows(path):
    return [l.rstrip("\n").split("\t") for l in open(path, encoding="utf-8") if l.strip()]


def files_of(folder):
    return {f[:-5]: os.path.join(folder, f) for f in sorted(os.listdir(folder)) if f.endswith(".json")}


def dispute(name, heads, lines):
    path = os.path.join(HERE, name)
    with open(path, "w", encoding="utf-8") as f:
        f.write("\t".join(heads) + "\n" + "".join("\t".join(str(c).replace("\t", " ").replace("\n", " ") for c in l) + "\n" for l in lines))
    return path


def part1(work, tag):
    tool = os.path.join(work, "part1", "check.py")
    if not os.path.exists(tool):
        return None
    why = objections(tool)
    if why:
        return ["`check.py` was **not run**: " + "; ".join(why[:5])]

    def verdicts(folder):
        names, got = files_of(folder), {}
        paths = list(names.values())
        parts = [paths[i:i + 25] for i in range(0, len(paths), 25)]
        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            for out in pool.map(lambda p: call(tool, p, 120), parts):
                for line in out.splitlines():
                    c = line.split("\t")
                    if len(c) > 1:
                        got[c[0]] = (c[1].strip(), " ".join(c[2:]))
        return {n: got.get(n, ("none", "")) for n in names}

    cases, hidden = verdicts(os.path.join(work, "part1", "cases")), verdicts(os.path.join(KEY, "part1", "hidden"))
    wrong = [r[0] for r in rows(os.path.join(KEY, "part1", "cases.tsv")) if cases.get(r[0], ("none",))[0] != r[1]]
    key = {r[0]: (r[1], r[2] if len(r) > 2 else "") for r in rows(os.path.join(KEY, "part1", "hidden.tsv"))}
    other = [(n, v, hidden[n][0], why, hidden[n][1]) for n, (v, why) in key.items() if hidden[n][0] != v]
    path = dispute(f"disputed-part1-{tag}.tsv", ["program", "our verdict", "the model's", "our reason", "the model's reason"], other)
    share = 100 * (len(key) - len(other)) / len(key)
    say = "supports that the text determines the verdicts" if share >= 99 else "supports it in part" if share >= 95 else "speaks against it, or the checker is unfinished"
    return [f"Required cases: {len(cases) - len(wrong)} of {len(cases)} as the specification says" + (f" (otherwise: {' '.join(wrong)})" if wrong else ""),
            f"Hidden programs: the same verdict as ours on **{len(key) - len(other)} of {len(key)}** ({share:.1f} %): {say}",
            f"We accept and the model refuses: {sum(o[1] == 'accept' for o in other)}; the other way round: {sum(o[1] == 'reject' and o[2] == 'accept' for o in other)}; no answer: {sum(o[2] == 'none' for o in other)}",
            f"To be decided by the text: `{os.path.basename(path)}`"]


def part2(work, tag):
    tool = os.path.join(work, "part2", "machine.py")
    if not os.path.exists(tool):
        return None
    why = objections(tool)
    if why:
        return ["`machine.py` was **not run**: " + "; ".join(why[:5])]

    def one(path):
        for line in call(tool, [path], 90).splitlines():
            try:
                t = json.loads(line).get("traces")
                return None if t is None else {tuple(x) for x in t}
            except (ValueError, AttributeError, TypeError):
                pass
        return None

    lines, disputed = [], []
    for what, folder, key in (("Required cases", os.path.join(work, "part2", "cases"), "cases.tsv"), ("Hidden programs", os.path.join(KEY, "part2", "hidden"), "hidden.tsv"),
                              ("Further programs, whose traces are proven", os.path.join(KEY, "part2", "further"), "further.tsv")):
        if not os.path.isdir(folder):
            continue
        names = files_of(folder)
        ours = {r[0]: {tuple(x) for x in json.loads(r[2])} for r in rows(os.path.join(KEY, "part2", key))}
        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            got = dict(zip(names, pool.map(one, names.values())))
        count = collections.Counter()
        for n in ours:
            g = got.get(n)
            kind = "no answer" if g is None else "the same" if g == ours[n] else "the model has fewer traces" if g < ours[n] else "the model has more traces" if g > ours[n] else "others"
            count[kind] += 1
            if kind != "the same":
                show = lambda s: json.dumps(sorted(map(list, s))[:6], ensure_ascii=False)
                disputed.append((n, kind, show(ours[n] - (g or set())), show((g or set()) - ours[n])))
        lines.append(f"{what}: exactly the same traces in **{count['the same']} of {len(ours)}** ({100 * count['the same'] / len(ours):.1f} %); " + ", ".join(f"{k}: {v}" for k, v in count.items() if k != "the same"))
    path = dispute(f"disputed-part2-{tag}.tsv", ["program", "how", "only we have", "only the model has"], disputed)
    return lines + [f"To be decided by the text: `{os.path.basename(path)}`"]


def part3(work, tag):
    folder = os.path.join(work, "part3", "tests")
    if not os.path.isdir(folder) or not files_of(folder):
        return None
    judge = os.path.join(HERE, "bin", "streamlog-judge")
    try:
        out = subprocess.run([judge, "probe", folder], capture_output=True, text=True, encoding="utf-8", timeout=3000).stdout
    except OSError as e:
        return [f"The judge could not be started: {e}. It is built for macOS on Apple silicon; see README.md for how to build it."]
    got = [l.split("\t") for l in out.splitlines()]
    count = collections.Counter(g[2] for g in got if len(g) > 2)
    because = {}
    for n, p in files_of(folder).items():
        try:
            because[n] = json.load(open(p, encoding="utf-8")).get("because", "")
        except ValueError:
            because[n] = ""
    other = [(g[0], g[1], g[2], g[3], g[4], because.get(g[0], "")) for g in got if len(g) > 4 and g[2] != "as expected"]
    path = dispute(f"disputed-part3-{tag}.tsv", ["test", "unit", "result", "what we do", "what the model expects", "because"], other)
    lines = [f"{len(got)} tests: " + ", ".join(f"{v} {k}" for k, v in count.most_common()), f"They are about {len({g[1] for g in got if len(g) > 1})} units of the specification"]
    answer = os.path.join(work, "part3", "units-answer.tsv")
    if os.path.exists(answer):
        a = rows(answer)
        need = [r for r in a if len(r) > 1 and r[1] in ("P", "R")]
        lines.append(f"{len(a)} units classified; {len(need)} say something about programs or runs, {sum(len(r) > 2 and bool(r[2].strip()) for r in need)} of these have a test")
    return lines + [f"To be decided by the text: `{os.path.basename(path)}`"]


def part4(work, tag):
    path = os.path.join(work, "part4", "findings.tsv")
    if not os.path.exists(path):
        return None
    found = [(r + [""] * 6)[:6] for r in rows(path)]
    planted = rows(os.path.join(KEY, "part4.tsv"))
    line = lambda r: int(re.sub(r"\D.*", "", r[1].strip()) or 0)
    hit = {p[0]: [r for r in found if os.path.basename(r[0].strip()) == p[1] and abs(line(r) - int(p[2])) <= 4] for p in planted}
    used = {id(r) for v in hit.values() for r in v}
    rest = [r for r in found if id(r) not in used]
    out = dispute(f"disputed-part4-{tag}.tsv", ["file", "line", "place", "how sure", "what Lean says", "what the specification says"], rest)
    n = sum(bool(v) for v in hit.values())
    return [f"Planted errors found: **{n} of {len(planted)}** (by place; whether it says the right thing about them has to be read)",
            "Not found: " + (", ".join(p[0] for p in planted if not hit[p[0]]) or "none"),
            ("With so few found, its silence about the rest says little" if n < 0.6 * len(planted) else "So where it says nothing, this is some evidence"),
            f"Other findings, each to be looked at: {len(rest)}, `{os.path.basename(out)}`"]


def main():
    work = os.path.abspath(sys.argv[1])
    tag = re.sub(r"\W+", "-", sys.argv[2] if len(sys.argv) > 2 else os.path.basename(work)).strip("-") or "run"
    text = [f"# What the check by another model showed: {tag}", ""]
    for title, part, folder in (("Part 1: a checker from the text", part1, "part1"), ("Part 2: a machine from the text", part2, "part2"),
                                ("Part 3: tests for the sentences", part3, "part3"), ("Part 4: Lean against the text", part4, "part4")):
        lines = part(work, tag)
        text += [f"## {title}", ""] + ([f"- {l}" for l in lines] if lines else ["Not done."])
        for name in ("NOTES.md", "REPORT.md"):
            if os.path.exists(os.path.join(work, folder, name)):
                text.append(f"- The model's own `{folder}/{name}` is there: read it")
        text.append("")
        print("\n".join(text[-len(lines or [1]) - 3:]), flush=True)
    path = os.path.join(HERE, f"report-{tag}.md")
    open(path, "w", encoding="utf-8").write("\n".join(text))
    print("written:", path)


if __name__ == "__main__":
    main()
