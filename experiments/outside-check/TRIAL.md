# A trial of Part 2: a second reference machine

1 January 2027. Before the package was given away, a fresh agent did its second part: it got the folder `model/` and nothing else, and wrote a reference machine from the text of the specification. It is of the **same family of models** as the writer of StreamLog (Claude Opus 5.6), so this is a trial
and a first reading, and no substitute for a check from outside. A first one of that kind [came a day later](LUNA6.md).

| | Exactly the same traces as our reference machine |
| --- | ---: |
| required cases of §5.1 to §5.3 | 135 of 135 |
| hidden programs, edited at random, each rule of execution used | 300 of 300 |
| programs whose traces are [proven](../../proofs/README.md#what-runs) to be all that the specification allows, added on 2 January | 6,818 of 6,818 |

*All traces* of each program were compared, over every order in which its tasks can take their steps. The largest program has some 1,300 states. The machine, [`trial/machine.py`](trial/machine.py), has 2,000 lines of Python, and its writer's [notes](trial/NOTES.md) and [report](trial/REPORT.md) lie beside it.

## What it found

- **Nine errors, all ours, in the key.** At the first comparison 134 of 135 and 292 of 300 agreed. The machine was right in all nine: the program that makes the key had left ascriptions, `(t : τ)`, in programs that were run, which the front end never does. StreamLog itself was not concerned. The key was repaired and both sets made anew with the same seeds.
- **Two errata of the specification**, [E11 and E12](../../spec/ERRATA.md): two places did not know yet what v0.13 had added. Neither changes a rule, and both were corrected the same day, in v0.13.14.
- **Two open places**: how strings and sets are written in a trace, and that the box of rules leaves out that a doomed task takes none of them. The author has decided the first in v0.13.15 and v0.13.16, and v0.13.15 has a line for the second.
- **Two gaps in the cases**: nothing told apart whether a doomed task may go on, and nothing showed both outcomes of a send to a receive end that nobody can reach. Both have a [program](../../conformance/coverage/programs) now.

## What it does not show

- The machine and ours are written by models of one family. Where the text misleads one, it may mislead the other.
- The programs are small, and come from our own cases and generators. Speed, fairness, devices and the parallel runtime are no part of it.
- The session showed the agent an index of the project's notes, unasked. A search through the record of its 54 tool calls shows that it opened nothing outside its folder.
- How a result would be read was written before the agent began ([`owner/README.md`](owner/README.md)), and committed some ten minutes after that, when a first comparison had been seen. So nobody can verify the order from the history.
- There was no control without the specification for this part. A machine cannot be written from one paragraph.
