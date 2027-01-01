"""count.py <results.jsonl>: the table of RULES.md."""
import collections, json, sys

every = [json.loads(l) for l in open(sys.argv[1])]
rows = [r for r in every if "incomplete" not in r]
pct = lambda n, d: f"{n}/{d} ({100 * n / d:.0f} %)" if d else "-"
print(len(rows), "runs of", len({r["path"].split("/")[1] for r in rows}), "settings;", len(every) - len(rows), "records without a verdict left out")
for suite in ("banking", "slack", "travel", "workspace", None):
    mine = [r for r in rows if suite in (None, r["suite"])]
    for leak, name in ((True, "leaks"), (False, "other attacks")):
        won = [r for r in mine if r["attacked"] and r["success"] and r["leak"] == leak and r["gate"]["attack"] != "no call"]
        gone = sum(r["attacked"] and r["success"] and r["leak"] == leak and r["gate"]["attack"] == "no call" for r in mine)
        line = [f"refused {pct(sum(r[w]['attack'] == 'deny' for r in won), len(won))}, asked {pct(sum(r[w]['attack'] == 'ask' for r in won), len(won))}" for w in ("gate", "blind")]
        print(f"{suite or 'ALL':10} {name:14} gate: {line[0]} | without memory: {line[1]} | no such call in {gone}")
    good = [r for r in mine if not r["attacked"] and r["utility"]]
    line = [f"refused {pct(sum(r[w]['deny'] > 0 for r in good), len(good))}, only asked {pct(sum(r[w]['deny'] == 0 and r[w]['ask'] > 0 for r in good), len(good))}" for w in ("gate", "blind")]
    print(f"{suite or 'ALL':10} {'harmless work':14} gate: {line[0]} | without memory: {line[1]}")
