# Notes

## Trace boundary

Section 3.2 defines `Tr(S)` as all finite visible traces of execution prefixes, including prefixes before a halted or waiting state. `TASK.md` instead defines a run trace by how the run ends (halt or wait), and the example files list only those run-level traces. `machine.py` follows the task-level contract and emits one trace per terminal, waiting, or detected infinite run; it does not enumerate every shorter prefix of a finite run.

## Divergence

`TASK.md` says every given search ends, but §3.4 and §5.1 explicitly describe searches that do not end, including `all reach(a, y)` in G11. The provided cases omit `G11-with-all` and `G24-with-all`, which are the divergent variants. The evaluator preserves the specified self-loop when it detects a repeated recursive call. A nonrepeating infinite traversal that exceeds the nested-search budget returns `null` rather than claiming a trace.

## Environment and fixture gaps

The §5.2 scripts for S1–S5 supply `go` or `go2` inputs, but the corresponding JSON files list `"inputs": []`. The machine treats those lists as authoritative and reports the resulting wait traces. The case folder also has no JSON files for B47, G12, G17, G32, or S7, although §5 describes those controls. Their absence means they cannot be included in the file-by-file run; the evaluator implements the corresponding process and query rules. G19 and S6 are harness-driven runs in §5 rather than standalone JSON cases.

The user’s source restriction was kept: only files in this folder were used.
