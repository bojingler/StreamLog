# Part 3: each sentence of the specification, put to the test

The normative sections of the specification are cut into 1,179 numbered units (`units.tsv`: number, fingerprint, kind, line in `../spec.md`, text). For each that says something about programs, write small programs that **an implementation would treat wrongly if it violated the unit**, with what the specification says they must do. Somebody else will run them on the implementation.

**You write**

1. `tests/NAME.json`, one file for each test:

```json
{
  "unit": "1.8:049",
  "because": "string::to_int has no completion at a text with a blank, so `once` fails",
  "program": { "data": [], "ext": [ ], "predicates": [], "tables": [], "procedures": [], "main": { } },
  "inputs": [],
  "expect": { "traces": [["err(fail)", "✓"]] }
}
```

   `program` is in the neutral form (`../FORMAT.md`; `examples/` has some complete ones). `expect` is one of:
   - `"reject"`: the specification refuses the program before it runs; or `"accept"`: it takes it, and no more is said;
   - `{"traces": [...]}`: these are all traces that the program may show, over every order of steps;
   - `{"possible": [...], "impossible": [...]}`: these may show, and those may not. Either can be left out.

   What a trace is, and what the environment does with `inputs`, stands in `../part2/TASK.md` under these two headings.

2. `units-answer.tsv`, one line for **every** unit, in the order of `units.tsv`, no heading, with tabs between: the unit; a letter, `D` for a definition, motive or example that holds no demand of its own, `P` for a demand on which programs are accepted, `R` on what runs may show, `I` on the implementation that no trace shows (scheduling, exit status, resources), `M` for a mathematical claim; the names of your tests for it, separated by commas; a remark, if any, such as why no program can test it.

**How to choose.** One test for each `P` and `R` unit is good, three are better where there are borders: the smallest and the largest value, the empty set, the thing that is just still allowed beside the one that is just refused. Prefer what an implementer could easily overlook. Write tests where you can derive the answer from the text, and say in `because` from which place. **A test whose expectation is wrong costs us as much time as a fault, so check each by hand against the rules.** If there is not enough time for all units, go through the sections in this order: 3.3, 3.4, 1.8, 2.5, 3.1, 3.6, 2.4, 1.9, 1.1, 1.2, the rest; and say in `REPORT.md` how far you came.
