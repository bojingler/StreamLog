# A reference machine by a model of another family: GPT-6-Luna

2 January 2027. The author of the specification gave the [package](owner/README.md) to OpenAI's Codex with the model GPT-6-Luna, by their account the entry-level, low-cost model of its family. It did Part 2, the reference machine; Parts 1, 3 and 4 were not done. So this is the first look at StreamLog by
a model that is not of the family that wrote it.

**How it was run**, as the author reports it: in a separate copy of the folder `model/`, away from the project, and with access to that folder alone. The web was not switched off; the instructions forbid to search there for the project, and the model reports that it kept to that. We have not looked through the record of its
session. Of 1,037 lines of its program that are longer than a few signs, four are also in the machine of our [trial](TRIAL.md), such as `if __name__ == "__main__":`.

It wrote [`luna6/machine.py`](luna6/machine.py), 1,459 lines of Python with one function for each rule, [notes](luna6/NOTES.md) and a [report](luna6/REPORT.md). They are here as it left them.

## What came out

*All traces* of each program are compared, over every order in which its tasks can take their steps.

| | The same traces as ours | Different | No answer |
| --- | ---: | ---: | ---: |
| required cases of §5.1 to §5.3 | 135 of 135 | 0 | 0 |
| hidden programs | 289 of 300 | 0 | 11 |
| further programs, chosen after the first two rows were known | 485 of 500 | 5 | 10 |

The package has rules for [how to read a result](owner/README.md#how-to-read-the-result), written before anybody had used it. By these, 99 % in Part 2 would support that the text determines the traces, and 95 to 99 % supports it in part. Counted that way this result, 96.3 % of the hidden programs, **supports it in part**.

Then we asked why there was no answer. In all the cases that we looked at, the eleven hidden ones, the machine had met a limit of its own: it takes states for different that differ only in the names of channels, and gives up after 250,000 steps, and in one case a relation was too large for it. With these limits off, and its rules
as they were, all eleven give the same traces as ours.

**A harder test.** In the same way, with the limits off, it was held against 6,818 programs (6,607 different ones) whose traces are [proven](../../proofs/README.md#what-runs) to be all that the specification allows:

| | |
| --- | ---: |
| the same traces | 6,796 |
| different, since the machine adds what was visible in a run that never ends; its notes say that it does, and the task had promised that there would be no such program | 11 |
| different by **an error of the machine**: if a new channel is opened, its new name does not reach places inside of a constructor | 11 |
| the same, if these two places are changed | 6,818 |

That the error is the machine's is decided by the text. Two of the eleven are the server of §3.10 with ends, and §5.3 requires of it, as case B47, `out!7 out!7 ✓`. The machine says `δ`.

So **no difference was found that speaks against StreamLog or the specification.**

## What it found in the package

- **Five required cases were given without their inputs.** §5.2 gives S1 to S5 inputs by a script, and our files had none, so that the programs only came to wait. The notes say so, and they are right. With the inputs, the machine shows what §5.2 demands, in all five.
- **Our hidden programs had not shown its error.** Only two of the 435 programs put the name of a channel inside of a value, and both end in `δ` with the error and without it. The evaluation has a further set since, 495 programs with proven traces and S1 to S5 with their inputs. What a model gets to see has not changed, so that the next results can be compared with this one.
  The machine of our trial, by a model of our own family, gives the right traces for all 6,818.

## What it does not show

- One run, one model, one part. There was no control; a machine cannot be written without the text.
- The programs come from our own cases and generators, and are small. Speed, fairness, the devices and the parallel runtime are no part of it.
- Models of different families learn from much the same texts, and may misread the same sentence. A person has not done this yet.
- The list of the 11 and 11 was made by us, and we changed the machine to make it. Whoever wants to check that finds both changes, a few lines each, in [`against-proven.py`](against-proven.py).

## To repeat it

In a clone of the repository, with a smaller set than ours:

```sh
cargo build --release -p lowering
target/release/lowering explored conformance .claude/skills 60 1 > lines.jsonl
python3 experiments/outside-check/against-proven.py experiments/outside-check/luna6/machine.py lines.jsonl wider
python3 experiments/outside-check/against-proven.py experiments/outside-check/luna6/machine.py lines.jsonl wider inside endless
python3 experiments/outside-check/against-proven.py experiments/outside-check/trial/machine.py lines.jsonl
```

On 2 January these were 367 programs. The first comparison gave 14 differences, the second and the third none. That the traces in `lines.jsonl` are all that the specification allows is decided in Lean ([how](../../proofs/README.md#the-rust-programs-held-against-them)).
