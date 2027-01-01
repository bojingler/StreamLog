"""mutate.py <out> <number> <seed> <folder>...: programs of the folders, changed at random in the neutral form itself, so that they hold what no front end of ours would write."""
import copy, glob, json, os, random, sys

out, number, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed)
os.makedirs(out, exist_ok=True)
files = sorted(f for d in sys.argv[4:] for f in glob.glob(d + "/*.json") if os.path.getsize(f) < 7000)
base = [json.load(open(f)) for f in files]
BUILTIN = ["member", "int::add", "int::mul", "int::sub", "int::div", "ord::lt", "ord::le", "ord::eq", "ord::neq", "set::card", "set::union", "set::add", "set::min", "rat::add", "rat::make", "string::append", "string::length", "int::foo"]
WORDS = ["member", "once", "spawn", "nil", "pair", "list", "std::x", "a::b", "a::b::c", "snd::x", "count", "min", "wait"]
SIMPLE = [{"type": "int"}, {"type": "rat"}, {"type": "string"}, {"type": "set", "of": {"type": "int"}}, {"type": "data", "name": "list", "args": [{"type": "int"}]},
          {"type": "param", "name": "α", "name_free": False}, {"type": "param", "name": "α", "name_free": True}, {"type": "fut", "of": {"type": "int"}},
          {"type": "ch", "payload": {"type": "int"}, "promises": []}, {"type": "snd", "payload": {"type": "int"}, "promises": []}, {"type": "rcv", "payload": {"type": "int"}, "promises": [{"type": "int"}]},
          {"type": "data", "name": "option", "args": [{"type": "rat"}]}, {"type": "set", "of": {"type": "fut", "of": {"type": "int"}}}]
TERMS = [{"term": "int", "value": "0"}, {"term": "int", "value": "1"}, {"term": "set", "elements": []}, {"term": "con", "name": "nil", "args": []}, {"term": "con", "name": "none", "args": []},
         {"term": "string", "value": "x"}, {"term": "rat", "value": "1/2"}, {"term": "set", "elements": [{"term": "int", "value": "2"}]}]


def nodes(j, key, found=None, hold=None, at=None):
    """Every object that has the key, with the place where it stands."""
    found = [] if found is None else found
    if isinstance(j, dict):
        if key in j:
            found.append((j, hold, at))
        for k, v in j.items():
            nodes(v, key, found, j, k)
    elif isinstance(j, list):
        for i, v in enumerate(j):
            nodes(v, key, found, j, i)
    return found


def pick(items):
    return rng.choice(items) if items else None


def types(p):
    return [n for n in nodes(p, "type") if isinstance(n[0]["type"], str)]


def change(p):
    kind = rng.randrange(20)
    if kind in (0, 1):
        ts = types(p)
        n = pick(ts)
        if n and n[1] is not None:
            n[1][n[2]] = copy.deepcopy(rng.choice(SIMPLE) if rng.random() < .5 else pick(ts)[0])
    elif kind in (2, 3, 4):
        ts = nodes(p, "term")
        n = pick(ts)
        if n:
            n[1][n[2]] = copy.deepcopy(rng.choice(TERMS) if rng.random() < .4 else pick(ts)[0])
    elif kind == 5:
        n, t = pick(nodes(p, "term")), pick(types(p))
        if n and t:
            n[1][n[2]] = {"term": "ascription", "of": copy.deepcopy(n[0]), "as": copy.deepcopy(t[0])}
    elif kind in (6, 7):
        bodies = [c["body"] for q in p["predicates"] for c in q["clauses"] if c["body"]]
        b = pick(bodies)
        if b:
            i, j = rng.randrange(len(b)), rng.randrange(len(b))
            what = rng.randrange(3)
            if what == 0:
                del b[i]
            elif what == 1:
                b.insert(j, copy.deepcopy(b[i]))
            else:
                b[i], b[j] = b[j], b[i]
    elif kind in (8, 9):
        ps = [n for n in nodes(p, "process") if n[1] is not None]
        n = pick([x for x in ps if x[0]["process"] in ("act", "exists", "new channel", "new future")])
        if n:
            rest = n[0].get("then", n[0].get("in"))
            what = rng.randrange(3)
            if what == 0:
                n[1][n[2]] = rest
            elif what == 1:
                twice = copy.deepcopy(n[0])
                twice["then" if "then" in twice else "in"] = n[0]
                n[1][n[2]] = twice
            else:
                n[1][n[2]] = copy.deepcopy(pick(ps)[0])
    elif kind == 10:
        q = pick(nodes(p, "predicate"))
        if q:
            names = [x["name"] for x in p["predicates"] + p["tables"]] + BUILTIN
            q[0]["predicate"] = rng.choice(names)
    elif kind == 11:
        m = pick(nodes(p, "mode"))
        if m:
            m[0]["mode"] = "-" if m[0]["mode"] == "+" else "+"
    elif kind in (12, 13):
        a = pick(nodes(p, "form"))
        if a:
            a[0]["form"] = rng.choice(["tabled all", "@gpu all"])
    elif kind == 14:
        d = pick(p["predicates"] + p["tables"] + p["procedures"] + p["ext"] + p["data"])
        if d:
            every = [x["name"] for k in ("predicates", "tables", "procedures", "ext", "data") for x in p[k]] + [a["constructor"] for x in p["data"] for a in x["alternatives"]]
            old, new = d["name"], rng.choice(every + WORDS)
            if rng.random() < .7:
                text = json.dumps(p, ensure_ascii=False).replace(json.dumps(old, ensure_ascii=False), json.dumps(new, ensure_ascii=False))
                return json.loads(text)
            d["name"] = new
    elif kind == 15:
        d = pick(p["data"])
        if d:
            what = rng.randrange(4)
            if what == 0 and d["alternatives"]:
                del d["alternatives"][rng.randrange(len(d["alternatives"]))]
            elif what == 1 and d["alternatives"]:
                rng.choice(d["alternatives"])["args"].append(copy.deepcopy(rng.choice(SIMPLE)))
            elif what == 2:
                d["parameters"].append({"name": rng.choice(["α", "β"]), "name_free": rng.random() < .5})
            else:
                d["alternatives"] = []
    elif kind == 16:
        a = pick(nodes(p, "args"))
        if a and isinstance(a[0]["args"], list) and a[0]["args"]:
            args = a[0]["args"]
            i, j = rng.randrange(len(args)), rng.randrange(len(args))
            args[i], args[j] = args[j], args[i]
            if rng.random() < .3:
                del args[i]
    elif kind == 17:
        n = pick(nodes(p, "query"))
        if n and "goal" in n[0] and n[0]["goal"] in ("call", "not"):
            n[0]["goal"] = "not" if n[0]["goal"] == "call" else "call"
        elif n and n[0].get("goal") == "aggregate":
            n[0]["aggregate"] = rng.choice(["count", "sum", "min", "max"])
    elif kind == 18:
        n = pick(nodes(p, "action"))
        if n:
            a = n[0]["action"]
            if a in ("call", "spawn"):
                n[0]["action"] = "spawn" if a == "call" else "call"
            elif a == "unify":
                n[0]["left"], n[0]["right"] = n[0]["right"], n[0]["left"]
            elif a == "send" and n[0]["capabilities"]:
                n[0]["capabilities"].append(copy.deepcopy(rng.choice(n[0]["capabilities"])))
    else:
        t = pick(p["tables"])
        n = pick(nodes(p, "capacity"))
        if t and t["rows"] and rng.random() < .7:
            row = rng.choice(t["rows"])
            if row:
                row[rng.randrange(len(row))] = copy.deepcopy(rng.choice(TERMS))
        elif n:
            n[0]["capacity"] = 0
    return p


made, seen = 0, set()
while made < number:
    p = copy.deepcopy(rng.choice(base))
    before = json.dumps(p)
    for _ in range(rng.choice([1, 1, 1, 2, 2, 3])):
        p = change(p)
    text = json.dumps(p, ensure_ascii=False)
    if json.dumps(p) != before and text not in seen and len(text) < 20000:
        seen.add(text)
        made += 1
        open(f"{out}/M{made:05d}.json", "w").write(text)
