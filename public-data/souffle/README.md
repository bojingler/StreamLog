# StreamLog beside Soufflé

[Soufflé](https://souffle-lang.github.io) is the best known engine for Datalog. This folder holds a comparison that anybody can repeat: the same rules and the same facts for both, on one machine. It is not a race that we expect to win. It shows for which questions StreamLog's bulk engine is a sensible choice, and what it lacks.

**This page was written before the first timed run** (31 December 2026), so that nobody could choose the questions by their results. Trials to compare the answers had been run before on a busy machine; we saw their times, changed no question because of them, and publish none of them. What changes later is named below, with the reason.

## The questions

| Group | Question | Sizes | Facts from |
| --- | --- | --- | --- |
| Soufflé's home | `hmmer`: a points-to analysis of a real C program | one | [Soufflé 2.5](https://github.com/souffle-lang/souffle/tree/2.5/tests/example), `tests/example` (UPL) |
| | `lubm`: a university as a knowledge base | one | the same |
| Known to all engines | `cspa`: a context-sensitive points-to analysis | httpd, postgresql, linux: 1.5, 4.7 and 9.5 million facts | the [data](https://huggingface.co/datasets/NemoYuu/flowlog_benchmark) of the [FlowLog](https://github.com/flowlog-rs/vldb26-artifact) paper (Apache-2.0) |
| | `galen`: a medical ontology | one | the same |
| Tuned for by nobody | `packages`: which package may need which, and which can no longer be installed if one is gone | the index of Ubuntu 26.04: `main`, `universe`, `all` | the machine's own package index |
| StreamLog's home | `closure`: all paths of a random graph | 5,000, 10,000 and 20,000 nodes | the data of the FlowLog paper |
| | `samegen`: same generation in the same graphs | the same | the same |

The last group is ours: nearly every pair is an answer there, and StreamLog multiplies bit matrices.

## The rules of the measurement

- **One set of rules.** The files `*.dl` here, and Soufflé's own for its two examples. [`tools/from-souffle.py`](../../tools/from-souffle.py) makes StreamLog's programs of them; nothing is changed by hand.
- **The same answers.** Every run prints the number of rows of each relation asked for. A time counts only if they agree.
- **Soufflé at its best**: version 2.5, compiled to a program with `-O3 -march=native` by Ubuntu's g++ 15.2, with 32-bit numbers (the ready-made package has 64, which took twice the memory and more time), with the rules as written and with its automatic schedule from a profile of a small input. Both are tried in the pilot, and the faster one is measured.
- **StreamLog as it is**: a released version, on the processor (`cores`), and on the GPU (`cuda`) as a further column.
- **Threads**: a pilot tries 8, 16, 32, 64 and 128 once for each engine and question, on one size; the best serves for all sizes of that question. Both engines are held to the same processors (`taskset`), spread over the chip, one for each core before the second.
- **Time** is from the start of the program to its end, with reading the files. Compiling Soufflé's program is given apart.
- **Medians of five**, the engines in turn, on a machine that does nothing else; of three where a run takes more than two minutes. A run ends after ten minutes; what does not finish is tried once and named.
- **Memory** is the largest that the process held; that of the GPU is not in it.
- **All results are published**, also where StreamLog is behind.

**Added before the first timed run, on the same day:** three rounds with 32 threads for each engine, also on a second machine with the same processor (Threadripper PRO 9985WX) and faster memory (modules in all 8 channels at 7,200 MT/s; the first machine has them in 7 at 6,400, since one broke), to see what the memory limits; `bandwidth.cpp` says what each machine's memory gives.

**Changed after a first pilot, which was thrown away:** at 16:51 on 31 December a pilot ran for 43 minutes in which the number of threads made no difference to either engine. Soufflé's programs had been generated without `-j`, and then they run on one thread whatever they are told later (52 s for `samegen` with 5,000 nodes instead of 2.3 s with 64 threads); that was our mistake and not Soufflé's. StreamLog had been given `--workers`, which does not
limit its bulk engine. So the programs are generated with `-j` now, and `taskset` holds both. Questions, sizes and the rest of the rules are as before.

## Repeat it

`setup.sh <folder>` fetches the facts and Soufflé (about 130 MB, checked by SHA-256), lays out the questions and compiles; `measure.py <folder>` measures. Linux on x86-64, with Ubuntu's package index for `packages`.

## Results

On an AMD Threadripper PRO 9985WX (64 cores, 128 threads) with an NVIDIA RTX 4090 and Ubuntu 26.04, alone on the machine. From the start of the program to its end, medians of five (of three for Soufflé in the last row), and the largest memory of the process. All engines gave the same numbers of rows in every run.

Soufflé was measured on 31 December 2026, 17:37 to 18:20, beside `1.0.0-beta.21`. StreamLog's columns are of `1.0.0-beta.24`, without its changelog and number: 1 January 2027, 12:12 to 12:18, with a pilot of its own. The [first results](https://github.com/bojingler/StreamLog/blob/v1.0.0-beta.22/public-data/souffle/README.md#results) stay at their tag.

| Question | Rows of the answer | Soufflé 2.5 | StreamLog, `cores` | StreamLog, `cuda` |
| --- | ---: | ---: | ---: | ---: |
| **Soufflé's home** | | | | |
| `hmmer` | 2,904 | 0.77 s, 33 MiB | 0.17 s, 92 MiB | 0.40 s |
| `lubm` | 54,487 | **0.04 s, 13 MiB** | 0.07 s, 43 MiB | 0.31 s |
| **Known to all engines** | | | | |
| `cspa`, httpd | 325 million | 21.44 s, 4,520 MiB | 1.76 s, 5,448 MiB | 2.65 s |
| `cspa`, postgresql | 317 million | 25.22 s, 5,012 MiB | 2.68 s, 6,148 MiB | 3.54 s |
| `cspa`, linux | 50 million | 6.63 s, 927 MiB | 2.57 s, 2,866 MiB | 2.76 s |
| `galen` | 24 million | 13.12 s, 1,488 MiB | 2.10 s, 2,547 MiB | 2.41 s |
| **Tuned for by nobody** | | | | |
| `packages`, main | 0.56 million | 0.22 s, 13 MiB | 0.09 s, 36 MiB | 0.34 s |
| `packages`, universe | 10.1 million | 2.07 s, 163 MiB | 0.52 s, 558 MiB | 0.78 s |
| `packages`, all | 10.7 million | 2.58 s, 173 MiB | 0.54 s, 618 MiB | 0.81 s |
| **StreamLog's home** | | | | |
| `closure`, 5,000 nodes | 24.7 million | 1.91 s, 500 MiB | 0.03 s, 207 MiB | 0.33 s |
| `closure`, 10,000 | 100 million | 6.54 s, 2,343 MiB | 0.07 s, 806 MiB | 0.53 s |
| `closure`, 20,000 | 400 million | 27.20 s, 10,083 MiB | 0.24 s, 3,139 MiB | 1.36 s |
| `samegen`, 5,000 | 24.7 million | 2.15 s, 543 MiB | 0.06 s, 205 MiB | 0.33 s |
| `samegen`, 10,000 | 100 million | 16.42 s, 2,496 MiB | 0.12 s, 842 MiB | 0.56 s |
| `samegen`, 20,000 | 400 million | 182.04 s, 9,394 MiB | 0.36 s, 3,447 MiB | 1.47 s |

Threads that served best in the pilots, for Soufflé and for StreamLog on `cores`: `hmmer` 16 and 32, `lubm` 8 and 8, `cspa` 32 and 128, `galen` 32 (with its own schedule) and 128, `packages` 16 and 64, `closure` 128 and 32, `samegen` 128 and 64. Soufflé's programs took 7 to 12 s to compile, once for each set of rules.

**That both days can stand in one table**: after StreamLog's runs each of Soufflé's questions but the longest (`samegen`, 20,000) ran once more. Eleven of the fourteen times were within about 6 % of the medians above. `hmmer` was 13 % longer, which its runs scatter more than, and two of `packages` took clearly longer than in their five runs, for a reason we do not know: main 0.55 s instead of 0.22, and universe 2.60 instead of 2.07. The table keeps the shorter ones.

**What it says**

- StreamLog was faster in all questions but `lubm`: 2.5 to 4.7 times for the packages, 2.6 to 12 times for `cspa`, 6.3 times for `galen` and 4.4 for `hmmer`. The large factors of the last group come from bit matrices, which fit few questions.
- **Soufflé needs less memory** outside the last group: StreamLog took 1.2 to 3.6 times as much. With `1.0.0-beta.21` it was two to eight times.
- Where the time of StreamLog goes: for `cspa`, linux, a third of it is the evaluation; the rest includes reading the 9.5 million facts.
- **The GPU helped in none of these questions.** With `1.0.0-beta.23` it was ahead in `cspa`, linux, and took five times as long as the processor for `cspa`, httpd. Now StreamLog leaves it in such questions as soon as the processor is better at them, and `cuda` takes 1.1 to 1.5 times as long as `cores` for `cspa` and `galen`, with more memory.
- Soufflé's runs of `hmmer` scattered between 0.40 and 1.37 s; the others were mostly within a fifth of each other.

**What it does not say.** The rules are taken as others have written them. Somebody who knows Soufflé well might order the atoms better than its own schedule does, or choose other data structures. Rules with values computed in a recursion, records or floating-point numbers do not run on StreamLog at all ([what is refused](../../docs/integrations/souffle.md#what-it-refuses)). Seven questions are few.

### What the memory limits

Three rounds with 32 threads (31 December 2026, StreamLog `1.0.0-beta.21`), on the machine above and on one with the same processor and faster memory (Ubuntu 24.04 under WSL 2 on Windows 11; Soufflé's programs compiled there with g++ 13.3).

| 32 threads | First machine | Second machine | Ratio |
| --- | ---: | ---: | ---: |
| memory, triad | 113 GB/s | 202 to 207 GB/s | 1.8 |
| `galen`, StreamLog | 3.96 s | 2.92 s | 1.36 |
| `galen`, Soufflé | 13.38 s | 10.57 s | 1.27 |
| `closure` 5,000, Soufflé | 2.23 s | 1.75 s | 1.27 |
| `packages` universe, Soufflé | 2.54 s | 1.55 s | 1.64 |
| `packages` universe, StreamLog | 0.88 s | 0.80 s | 1.10 |
| `cspa` httpd, Soufflé | 21.97 s | 19.14 s | 1.15 |
| `samegen` 5,000, Soufflé | 3.32 s | 2.94 s | 1.13 |
| `cspa` httpd, StreamLog | 2.72 s | 2.93 s | 0.93 |

A question that only waits for the memory would gain the full 1.8. With 32 threads none does; `galen` gains a part of it in both engines. The systems differ, too, so differences of a tenth mean little. Questions that take less than 0.2 s are left out for that reason, and `hmmer`, whose times scatter too much.
