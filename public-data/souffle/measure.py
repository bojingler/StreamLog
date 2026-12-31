"""measure.py <folder> <pilot|final|same|table> [--budget <seconds>] [<question>/<size>...]: the measurement of README.md in this folder.

pilot  tries the numbers of threads, once each, and Soufflé's rules as written and with its automatic schedule
final  five rounds with the best of the pilot (three if a run takes more than two minutes), the engines in turn; what is measured already is not measured again, so it can be stopped and go on
same   three rounds with 32 threads for every engine, on the sizes of the pilot: to compare machines
table  the medians as Markdown
"""
import collections, json, os, re, statistics, subprocess, sys, time

SIZES = {"hmmer": ["one"], "lubm": ["one"], "cspa": ["httpd", "postgresql", "linux"], "galen": ["one"],
         "packages": ["main", "universe", "all"], "closure": ["5K", "10K", "20K"], "samegen": ["5K", "10K", "20K"]}
PILOT = {"cspa": "httpd", "packages": "universe", "closure": "5K", "samegen": "5K"}
THREADS, LIMIT, ROUNDS, LONG = [8, 16, 32, 64, 128], 600, 5, 120
ENGINES = ["souffle", "souffle-auto", "streamlog", "streamlog-cuda"]


def processors(threads, kept={}):
    """The processors for so many threads: spread over the parts of the chip with a cache of their own, one for each core before the second."""
    if not kept:
        rows = [list(map(str, x.split(","))) for x in subprocess.run(["lscpu", "-p=cpu,core,cache"], capture_output=True, text=True).stdout.splitlines() if x[0] != "#"]
        cores, seen = collections.defaultdict(list), collections.Counter()
        for cpu, core, cache in rows:
            cores[cache.split(":")[-1], core].append(cpu)
        for (cache, core), cpus in cores.items():
            for i, cpu in enumerate(cpus):
                kept[cpu] = i, seen[cache], int(cache or 0)
            seen[cache] += 1
    return ",".join(sorted(kept, key=kept.get)[:threads])


def command(root, engine, q, size, threads):
    facts, limit = f"{root}/work/{q}/{size}", ["taskset", "-c", processors(threads)]
    if engine.startswith("souffle"):
        return limit + [f"{root}/bin/{q}" + engine[7:], "-F", facts, "-D", f"{root}/out", "-j", str(threads)]
    return limit + [f"{root}/bin/streamlog", "run", f"{facts}/{q}.kl1", "--workers", str(threads), "--device", "cuda" if "cuda" in engine else "cores"]


def run(root, engine, q, size, threads):
    begin = time.perf_counter()
    p = subprocess.Popen(command(root, engine, q, size, threads), stdin=subprocess.DEVNULL, stdout=open(f"{root}/out/last", "w"), stderr=subprocess.STDOUT)
    while True:     # wait4 gives the memory of this process alone
        pid, status, use = os.wait4(p.pid, os.WNOHANG)
        if pid:
            break
        if time.perf_counter() - begin > LIMIT:
            p.kill()
            _, status, use = os.wait4(p.pid, 0)
            break
        time.sleep(0.002)
    seconds = time.perf_counter() - begin
    p.returncode = 0
    text = open(f"{root}/out/last").read()
    rows = dict(re.findall(r'^(\w+)\t(\d+)$|^sizes!counted\("(\w+)",(\d+)\)$', text, re.M) and
                [(a or c, int(b or d)) for a, b, c, d in re.findall(r'^(\w+)\t(\d+)$|^sizes!counted\("(\w+)",(\d+)\)$', text, re.M)])
    state = "late" if seconds > LIMIT else "ok" if status == 0 and rows else "failed: " + text[-200:]
    return {"engine": engine, "question": q, "size": size, "threads": threads, "seconds": round(seconds, 4), "mib": round(use.ru_maxrss / 1024), "state": state, "rows": rows}


def load(path):
    return [json.loads(x) for x in open(path)] if os.path.exists(path) else []


def main(argv):
    root, what, rest = os.path.abspath(argv[0]), argv[1], argv[2:]
    budget = float(rest[rest.index("--budget") + 1]) if "--budget" in rest else 1e9
    only = [x for x in rest if "/" in x]
    begin, log = time.time(), f"{root}/{what}.jsonl"
    os.makedirs(f"{root}/out", exist_ok=True)

    def keep(r):
        with open(log, "a") as f:
            f.write(json.dumps(r) + "\n")
        print(time.strftime("%H:%M:%S"), r["engine"], r["question"], r["size"], r["threads"], r["seconds"], r["mib"], r["state"][:80], flush=True)
        time.sleep(0.5)

    if what == "pilot":
        done = {(r["engine"], r["question"], r["threads"]) for r in load(log)}
        for q in SIZES:
            size = PILOT.get(q, SIZES[q][0])
            if only and f"{q}/{size}" not in only:
                continue
            for e in ENGINES:
                for t in THREADS:
                    if (e, q, t) not in done and time.time() - begin < budget:
                        keep(run(root, e, q, size, t))
    elif what == "final":
        best = {}
        for r in load(f"{root}/pilot.jsonl"):
            k = r["engine"].replace("-auto", ""), r["question"]
            if r["state"] == "ok" and (k not in best or r["seconds"] < best[k][0]):
                best[k] = r["seconds"], r["threads"], r["engine"]
        weight = lambda r: ROUNDS if r["state"] != "ok" else 2 if r["seconds"] > LONG else 1
        have = collections.Counter()
        for r in load(log):
            have[r["engine"].replace("-auto", ""), r["question"], r["size"]] += weight(r)
        engines = [e for e in ENGINES if e != "souffle-auto"]
        for turn in range(ROUNDS):
            for q in SIZES:
                for size in SIZES[q]:
                    if only and f"{q}/{size}" not in only:
                        continue
                    for e in engines if turn % 2 == 0 else engines[::-1]:
                        if have[e, q, size] <= turn and (e, q) in best and time.time() - begin < budget:
                            r = run(root, best[e, q][2], q, size, best[e, q][1])
                            keep(r)
                            have[e, q, size] += weight(r)
    elif what == "same":
        best = {}
        for r in load(f"{root}/pilot.jsonl"):
            if r["state"] == "ok" and r["engine"].startswith("souffle") and (r["question"] not in best or r["seconds"] < best[r["question"]][0]):
                best[r["question"]] = r["seconds"], r["engine"]
        have = collections.Counter((r["engine"], r["question"]) for r in load(log))
        for turn in range(3):
            for q in SIZES:
                for e in [best.get(q, (0, "souffle"))[1], "streamlog"]:
                    if have[e, q] <= turn and time.time() - begin < budget and os.path.isdir(f"{root}/work/{q}/{PILOT.get(q, SIZES[q][0])}"):
                        keep(run(root, e, q, PILOT.get(q, SIZES[q][0]), 32))
                        have[e, q] += 1
    else:
        runs, engines = collections.defaultdict(list), [e for e in ENGINES if e != "souffle-auto"]
        for r in load(f"{root}/final.jsonl"):
            runs[r["question"], r["size"], r["engine"].replace("-auto", "")].append(r)
        print("| Question | Rows | " + " | ".join(engines) + " |\n| --- | ---: |" + " ---: |" * len(engines))
        for q in SIZES:
            for size in SIZES[q]:
                rows = [r["rows"] for e in engines for r in runs[q, size, e] if r["state"] == "ok"]
                if not rows:
                    continue
                cells = []
                for e in engines:
                    ok = [r for r in runs[q, size, e] if r["state"] == "ok"]
                    how = f"{len(ok)} runs, {ok[0]['threads']} threads" + (", its own schedule" if "auto" in ok[0]["engine"] else "") if ok else ""
                    cells.append(f"{statistics.median(r['seconds'] for r in ok):.2f} s, {statistics.median(r['mib'] for r in ok):,.0f} MiB ({how})" if ok else
                                 "not in 10 min" if any(r["state"] == "late" for r in runs[q, size, e]) else "-")
                same = "" if all(r == rows[0] for r in rows) else " **NOT THE SAME**"
                print(f"| {q} {size} | {sum(rows[0].values()):,}{same} | " + " | ".join(cells) + " |")


main(sys.argv[1:])
