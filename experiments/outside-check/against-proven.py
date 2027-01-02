"""against-proven.py <machine.py> <lines> [wider] [inside] [endless]: holds a reference machine that somebody wrote from the specification against programs
whose traces are proven to be all that the specification allows.

`lines` is what `lowering explored conformance .claude/skills <count> <seed>` prints, after `proofs/Run/Explore.lean` has accepted it (proofs/README.md,
*The Rust programs held against them*). Without further words the machine is started as a program, 90 seconds for each.

The others are for `luna6/machine.py`, and none of them touches another rule:
  wider    states that differ only in names of channels, futures, variables, groups and tasks count as one, and its limits are off
  inside   a new name reaches the places inside of a constructor, too (the one error of that machine)
  endless  nothing is added for a run without an end
"""
import json, os, re, subprocess, sys, tempfile, threading, time, types

tool, lines, *how = sys.argv[1:]
NAME = re.compile(r"__[a-z]\d+")
MARKS = {'"': '\\"', "\\": "\\\\", "\n": "\\n", "\t": "\\t", "\r": "\\r"}


def value(t):
    """The written form of a value (§1.2)."""
    kind = t["term"]
    if kind in ("int", "rat"):
        return t["value"]
    if kind == "string":
        plain = lambda n: not (n < 32 or 127 <= n <= 159 or n in (0x2028, 0x2029, 0xFEFF))
        return '"' + "".join(MARKS.get(c) or (c if plain(ord(c)) else "\\u{%x}" % ord(c)) for c in t["value"]) + '"'
    if kind == "con":
        return t["name"] + ("(" + ",".join(map(value, t["args"])) + ")" if t.get("args") else "")
    return "{" + ",".join(map(value, t["elements"])) + "}"


def error(e):
    return e[0] + ("(" + error(e[1:]) + ")" if len(e) > 1 else "")


def written(trace):
    """A trace of the lines, as TASK.md of Part 2 wants it."""
    out = []
    for x in trace["trace"]:
        label = x["label"]
        out.append(x["channel"] + ("!" if label == "out" else "?") + value(x["value"]) if label in ("out", "in") else f"{label}({error(x['error'])})")
    return tuple(out + {"ok": ["✓"], "dead": ["δ"]}.get(trace["end"], []))


def started(program, inputs):
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, "p.json")
        with open(path, "w", encoding="utf-8") as f:
            json.dump({"program": program, "inputs": inputs}, f)
        try:
            out = subprocess.run([sys.executable, "-I", os.path.abspath(tool), path], capture_output=True, text=True, timeout=90, encoding="utf-8", cwd=folder).stdout
            return json.loads(out.splitlines()[0])["traces"]
        except (subprocess.TimeoutExpired, IndexError, ValueError):
            return None


def widened():
    text = open(tool, encoding="utf-8").read()
    if "endless" in how:
        add = "traces.add(tuple(trace)); return"
        assert text.count(add) == 1
        text = text.replace(add, "return")
    module = types.ModuleType("machine")
    exec(compile(text, tool, "exec"), module.__dict__)

    class Wider(module.Machine):
        global_steps = property(lambda self: 0, lambda self, n: None)

        def check_budget(self):
            if time.time() > self.until:
                raise TimeoutError

        def search_from_stack(self, stack, facts=None, fact_mode=False, limit=0):
            return super().search_from_stack(stack, facts, fact_mode, 10**9)

        def pure_search(self, query, facts=None, fact_mode=False, first=False, limit=0):
            return super().pure_search(query, facts, fact_mode, first, 10**9)

        def fingerprint(self, st, at):
            # Texts that are equal after a renaming by first occurrence belong to states that are the same up to names.
            part = lambda xs: " ; ".join(sorted((repr(self.freeze(x)) for x in xs), key=lambda t: NAME.sub("_", t)))
            tasks = [{k: v for k, v in t.items() if k != "id"} for t in st["tasks"]]
            whole = " | ".join([str(at), part(tasks)] + [part(list(st[k].items())) for k in ("phi", "mail", "groups")])
            number = {}
            return NAME.sub(lambda m: number.setdefault(m[0], f"#{len(number)}"), whole)

        def apply(self, t, theta):
            t = super().apply(t, theta)
            new = theta.get(t[1]) if "inside" in how and isinstance(t, tuple) and t and t[0] in ("name", "end") else None
            return (t[0], new[1]) + t[2:] if isinstance(new, tuple) and new[0] == "name" else t

    def run(program, inputs):
        machine = Wider(program)
        machine.until = time.time() + 90
        try:
            return machine.run(inputs)
        except TimeoutError:
            return None

    return run


def main():
    run, count = widened() if "wider" in how else started, {"the same": 0, "different": 0, "no answer": 0}
    for line in open(lines, encoding="utf-8"):
        d = json.loads(line)
        right, got = {written(t) for t in d["traces"]}, run(d["program"], d["inputs"])
        kind = "no answer" if got is None else "the same" if {tuple(t) for t in got} == right else "different"
        count[kind] += 1
        if kind != "the same":
            print(f"{kind}: {d['id']}", "" if got is None else json.dumps([sorted(map(list, right))[:3], sorted(map(list, got))[:3]], ensure_ascii=False), flush=True)
    print(", ".join(f"{k}: {n}" for k, n in count.items()))


sys.setrecursionlimit(200000)
threading.stack_size(1 << 29)
thread = threading.Thread(target=main)
thread.start()
thread.join()
