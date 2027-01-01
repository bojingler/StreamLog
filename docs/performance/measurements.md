# Speed

`streamlog bench`, the classics of `examples/` and six public graphs, release builds, on machines given to
StreamLog alone for the run. Each number is the median of five runs, of three for the graphs and the largest
sizes. Only the latest numbers of each machine are here; what each change gained is in
[`CHANGELOG.md`](../../CHANGELOG.md). Bulk queries were timed with `1.0.0-beta.5` (`4059cda`), and what searches top-down with
`1.0.0-beta.7` (`b57e2b5`), which changed nothing in the bulk engine: all on 2026-12-25. The M4 Max was timed again on 2026-12-30 with
`1.0.0-beta.14` (`92bc66e`): closures, batches, the classics but the board of twelve, and whole programs; a number from two passes is the mean of their medians. The public graphs, the rate of inferences and the board of twelve queens were not timed again: they are of 2026-12-25. Questions about a relation that changes, and
sets that are built, and whole programs with bulk queries, were timed there with `1.0.0-beta.16` (`84904d0`) on the same day.

| Machine | Processor | GPU | System |
| --- | --- | --- | --- |
| M4 Max | Apple M4 Max, 12 performance and 4 efficiency cores | its own, through Metal and OpenCL | macOS (Darwin 27.3) |
| Linux | AMD Threadripper PRO 9985WX, 64 cores, 128 threads | NVIDIA GeForce RTX 4090 | Ubuntu 26.04 |
| Windows | the same processor | two NVIDIA GeForce RTX 5090 | Windows 11 |

The memory of the two differs: the Linux machine has modules in seven of its eight channels, at 6,400 MT/s, since one broke and could not be replaced yet; the Windows machine has all eight, at 7,200 MT/s. What the memory limits can be up to 29 % faster there for that reason alone.

**Public graphs.** Two questions that papers on Datalog engines ask: which node reaches which, and which two nodes are of
the same generation. Each cell gives the seconds of the evaluation and, after the stroke, of the whole program from its
start to its answer, reading the file included, on `cores`; a GPU took about as long for the evaluation and longer for the
whole. Since `1.0.0-beta.10` uneven graphs take less time on many threads than the table says. Under Linux, timed again on
2026-12-26, `loc-Brightkite` took 0.41 / 0.58, and the evaluation of `fe_sphere` 0.23.

| Question and graph | Rows | M4 Max | Linux | Windows | GPUlog, H100 | Soufflé, 32 cores |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Reachability, `p2p-Gnutella31` | 884,179,859 | 0.53 / 1.74 | 0.34 / 1.18 | 0.46 / 1.43 | 5.58 | 96.82 |
| Reachability, `fe_body` | 156,120,489 | 0.15 / 0.40 | 0.07 / 0.29 | 0.25 / 0.53 | 3.76 | 23.40 |
| Same generation, `fe_body` | 408,399,724 | 0.82 / 1.40 | 0.68 / 1.12 | 0.58 / 1.14 | 5.05 | 74.26 |
| Same generation, `fe_sphere` | 205,797,714 | 0.31 / 0.68 | 0.29 / 0.54 | 0.23 / 0.53 | 2.36 | 48.12 |
| Same generation, `loc-Brightkite` | 92,386,346 | 1.15 / 1.35 | 0.93 / 1.11 | 0.91 / 1.21 | 3.42 | 48.18 |
| Same generation, `CA-HepTh` | 74,609,340 | 0.04 / 0.19 | 0.09 / 0.21 | 0.07 / 0.23 | 2.79 | 20.12 |
| Same generation, `ego-Facebook` | 15,015,116 | 0.11 / 0.14 | 0.12 / 0.17 | 0.14 / 0.21 | 1.23 | 17.01 |

The two columns on the right are not ours: they are what the paper on
[GPUlog](https://arxiv.org/abs/2311.02206) reports for itself on an NVIDIA H100 and for Soufflé on a server with an AMD EPYC
7543P. The numbers of rows agree with the paper's. **It is no race on equal terms**: the machines differ, we did not run the
other engines, and we found no word in the paper on whether its times include loading the graph. Above all the method
differs. Those engines join tables, sort and merge them; here the same generation is computed as products of bit matrices, and
reachability so or for each start by itself (both below). These graphs were chosen because their constants, at most 65,536, fit
the matrices.

**What others have.** Bit matrices for exactly these two questions are not new: [RecStep](https://arxiv.org/abs/1812.03975) (2018) evaluates them so, on the
cores of one machine. Among engines that join, [SRDatalog](https://arxiv.org/abs/2604.20073) (April 2026) is newer than GPUlog, and reports 3.23 s for the same
generation of `fe_body` and 1.04 s for that of `fe_sphere` on an NVIDIA RTX 6000 Ada. Its aim, as FlowLog's and Soufflé's, are rules with many joins, as
program analysis has them. For three of its questions of that kind it reports 0.73 s (`cspa`, httpd), 0.96 s (`cspa`, postgresql) and 0.28 s (`galen`), without loading the facts. StreamLog took 1.76, 2.68 and 2.10 s from start to end, on
the processor of another machine ([comparison with Soufflé](../../public-data/souffle/README.md)): SRDatalog is ahead there.

**Closures as bit matrices.** A recursion over a binary relation of 64 to 65,536 constants goes over from joins to
products of bit matrices as soon as that is less work (`streamlog plan` says `dense, n = …`, and after which round). For the
closure of a ring of 4,096 constants, 16.8 million rows, the joins took 12.8 s on the cores of the M4 Max and 11.1 and
10.9 s on those of the Threadripper, the products 0.05 to 0.07 s. A product counts the inferences of the joins it
replaces and does not make them one by one: such a rate is no LIPS to compare with, and `streamlog bench` says so.

**Closures for each value.** A recursion whose clauses all pass the same argument on, as
`path(X, Z) :- edge(X, Y), path(Y, Z)` does with `Z`, is evaluated since `1.0.0-beta.5` for each value of this argument by
itself, on all threads, without sorting or merging anything: always with more than 65,536 constants, and below where a
sample says that it takes less time than the matrices. Here every inference is made by itself, as in the joins.

**Bottom-up**: `ext(path)`, the transitive closure of a random graph, in seconds. The first three sizes go over to bit
matrices; the last, a graph of 100,000 nodes and 105,000 edges, has too many constants for that and is evaluated for each
value, on the host whatever the device (105,207,411 inferences: the head rows that the rules derive).

| Rows of `ext(path)` | Machine | `cpu` | `cores` | `metal` | `opencl` | `cuda` | `cuda:1` | `ane` | `xpu` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 826,330 | M4 Max | 0.001 | 0.001 | 0.002 | 0.004 | | | 0.001 | 0.002 |
| | Linux | 0.003 | 0.003 | | 0.005 | 0.004 | | | 0.004 |
| | Windows | 0.003 | 0.003 | | 0.005 | 0.005 | 0.005 | | 0.004 |
| 5,100,800 | M4 Max | 0.006 | 0.005 | 0.006 | 0.007 | | | 0.005 | 0.006 |
| | Linux | 0.008 | 0.008 | | 0.011 | 0.011 | | | 0.010 |
| | Windows | 0.008 | 0.007 | | 0.010 | 0.010 | 0.010 | | 0.010 |
| 20,403,599 | M4 Max | 0.014 | 0.010 | 0.011 | | | | | 0.013 |
| | Linux | 0.015 | 0.021 | | | 0.018 | | | 0.022 |
| | Windows | 0.015 | 0.015 | | | 0.019 | 0.019 | | 0.021 |
| 99,420,876 | M4 Max | | 0.121 | 0.118 | | | | | 0.110 |
| | Linux | | 0.080 | | | 0.080 | | | 0.074 |
| | Windows | | 0.112 | | | 0.114 | 0.113 | | 0.109 |

**Batches**: 64 batches of 256 requests `path(k, y)` against `ext(path)`, four at a time, in seconds.

| Rows of `ext(path)` | Machine | `cpu` | `cores` | `metal` | `opencl` | `cuda` | `cuda:1` | `ane` | `xpu` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 826,330 | M4 Max | 0.063 | 0.035 | 0.056 | 0.079 | | | 0.034 | 0.036 |
| | Linux | 0.077 | 0.069 | | 0.079 | 0.060 | | | 0.063 |
| | Windows | 0.072 | 0.081 | | 0.088 | 0.074 | 0.067 | | 0.068 |
| 5,100,800 | M4 Max | 0.157 | 0.077 | 0.083 | 0.103 | | | 0.077 | 0.076 |
| | Linux | 0.186 | 0.146 | | 0.137 | 0.126 | | | 0.130 |
| | Windows | 0.183 | 0.202 | | 0.163 | 0.147 | 0.131 | | 0.135 |
| 20,403,599 | M4 Max | 0.303 | 0.140 | 0.130 | | | | | 0.136 |
| | Linux | 0.375 | 0.285 | | | 0.246 | | | 0.259 |
| | Windows | 0.360 | 0.335 | | | 0.230 | 0.229 | | 0.229 |
| 99,420,876 | M4 Max | | 0.044 | 0.061 | | | | | 0.047 |
| | Linux | | 0.083 | | | 0.081 | | | 0.086 |
| | Windows | | 0.096 | | | 0.097 | 0.092 | | 0.104 |

**Where a GPU pays.** Seldom, on these machines. At these closures no GPU was ahead of the processor beside it by more than
three thousandths of a second. One was ahead in three cases: at one public graph, `ego-Facebook`, by 4 to 30 %; at the batches
against 5 and 20 million rows, by 14 to 35 % on the NVIDIA cards, and by 7 % on the M4 Max against 20 million; and at joins over a dense relation, where the RTX 5090 was 1.3 to 2.4 times as fast as the cores
and the GPU of the M4 Max 1.8 times at 1,024 constants and no faster at 4,096, but there
the products of bit matrices are 20 to 170 times as fast as the joins of either. So the default, `cores`, is a good choice
everywhere, and `xpu`, which places each step by what it cost so far, stays close to it.

Since `1.0.0-beta.14` the host waits for a GPU three times in a round of joins and not twenty times. The first two closures of the table took 7 and 13 ms with `metal` before and take 2 and 6
now. A recursion that only the joins take, because its relation has three columns, still belongs on the cores of this machine: for 19.8 million rows 1.1 s on the cores and 2.2 with `metal` (3.0 before),
for 49.5 million 2.1 and 2.8 (3.9 before).

**Top-down**: the pure engine on the benchmark the numbers of the 1980s were given in, the naive reverse of a list of
thirty elements (496 calls). An inference is a call of a pure predicate; each task does the same work, alone on a worker.
In millions of inferences a second (M LIPS):

| Machine | 1 worker | Every thread |
| --- | ---: | ---: |
| M4 Max | 92.49 | 1043.08 on 16 |
| Linux | 65.30 | 3385.04 on 128 |
| Windows | 87.32 | 3632.16 on 128 |

A second run made 999, 3,494 and 3,679 M on every thread. For scale: the PSI machine of 1984 is usually quoted at about 30 K LIPS. And SICStus Prolog
[publishes](https://sicstus.sics.se/performance.html) 303 M LIPS for the naive reverse on one core of an Intel i7-4790, where its compiler makes machine code while the program runs: more
than three times what one worker makes here.

**The gigalips.** The plan of 1981 asked for 100 million to a billion logical inferences a second. One machine passes
the billion bottom-up since `1.0.0-beta.5`, and top-down since `1.0.0-beta.7` (above). Bottom-up an inference is a head row that a
rule derives, before those known already are left out, and each is made by itself:

| Closure, for each value; inferences a second | Inferences | M4 Max, 16 threads | Linux, 128 threads | Windows, 128 threads |
| --- | ---: | ---: | ---: | ---: |
| `p2p-Gnutella31` | 2,089,935,579 | (matrices) | 6.1 billion | 4.5 billion |
| `fe_body` | 549,031,288 | 3.5 billion | 7.4 billion | 2.2 billion |
| the sparse graph above | 105,207,411 | 0.9 billion | 1.3 billion | 0.9 billion |
| a ring of 4,096 constants, the plan forced (`streamlog bench --dense 4096`) | 4,296,015,872 | 25 billion | 58 billion | 43 billion |

Top-down, where an inference is a call in a search, as the 1980s counted, one machine comes to 3.6 billion, all threads
together, each with a task of its own; the M4 Max just reaches the billion. Joins of tables come to 533 million on an RTX 5090 (`--joins`). The products of bit matrices pass
the billion many times over, by a count of inferences that nobody made.

**Or-parallel**: one task and one `all` over a search tree of 1,024 leaves, each leaf thirty naive reversals (15,271,934
calls); the workers without a task of their own search parts of the tree. A `once` with its answer at the last leaf costs
about the same. In seconds:

| Machine | 1 worker | Every thread | Least |
| --- | ---: | ---: | ---: |
| M4 Max | 0.165 | 0.013 on 16 | 0.013 on 16 |
| Linux | 0.237 | 0.007 on 128 | 0.006 on 64 |
| Windows | 0.178 | 0.009 on 128 | 0.007 on 64 |

**The classics** (`examples/`): `streamlog run <file> --workers n` with the input given, the wall time of the whole
command from its start to its exit, reading and checking the program included. In seconds, by the number of workers:

| Program and input | Machine | 1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `nrev.kl1`, 20,000 lists of 30 | M4 Max | 0.316 | | | | | | | |
| | Linux | 0.442 | | | | | | | |
| | Windows | 0.395 | | | | | | | |
| `nrev.kl1`, 10 lists of 1,000 | M4 Max | 0.058 | | | | | | | |
| | Linux | 0.085 | | | | | | | |
| | Windows | 0.080 | | | | | | | |
| `queens.kl1`, `size 11` (2,680 solutions) | M4 Max | 0.201 | 0.105 | 0.057 | 0.034 | 0.024 | | | |
| | Linux | 0.274 | 0.141 | 0.074 | 0.042 | 0.026 | 0.019 | 0.020 | 0.027 |
| | Windows | 0.227 | 0.121 | 0.067 | 0.041 | 0.031 | 0.027 | 0.031 | 0.040 |
| `queens.kl1`, `size 12` (14,200 solutions) | M4 Max | 1.222 | 0.626 | 0.330 | 0.180 | 0.118 | | | |
| | Linux | 1.599 | 0.818 | 0.429 | 0.233 | 0.138 | 0.093 | 0.078 | 0.090 |
| | Windows | 1.299 | 0.681 | 0.368 | 0.207 | 0.139 | 0.101 | 0.094 | 0.105 |
| `ring.kl1`, `size 10000`, `rounds 100` (a million passes) | M4 Max | 0.277 | 0.279 | 0.285 | 0.297 | 0.296 | | | |
| | Linux | 0.451 | 0.501 | 0.545 | 0.552 | 0.571 | 0.552 | 0.561 | 0.567 |
| | Windows | 0.432 | 0.433 | 0.436 | 0.450 | 0.462 | 0.473 | 0.474 | 0.494 |
| `tree.kl1`, `leaves 500000` (999,999 tasks) | M4 Max | 0.343 | 0.189 | 0.122 | 0.110 | 0.106 | | | |
| | Linux | 0.641 | 0.400 | 0.355 | 0.253 | 0.226 | 0.229 | 0.223 | 0.251 |
| | Windows | 0.531 | 0.297 | 0.207 | 0.158 | 0.184 | 0.200 | 0.218 | 0.241 |

- **The queens** are one `all` over the whole search, which the workers without a task share. The board of twelve ran 10
  times as fast on the sixteen cores of the M4 Max as on one, 20 times on 64 threads under Linux and 14 times on 64
  under Windows; it takes a tenth of a second there, and more workers don't help.
- **The ring** has one token, so one task can run at a time: 3.6 million passes a second on the M4 Max, 1.8 to 2.3 million on the
  Threadripper. More workers don't help: under Linux 128 of them pass the token a quarter more slowly than one.
- **The tree** gains up to eight or sixteen workers: each task is short, and there is little to do beside spawning. A million tasks
  take about 40 MiB.
- **The naive reverse** of `nrev.kl1` is one task, and each list comes in and goes out through the channels: 31 M LIPS for
  the short lists and 86 M for the long ones on the M4 Max, 22 M and 59 M under Linux.

**Whole programs with bulk queries**: `examples/knowledge/exposure.kl1`, which evaluates a new instance of its rules in every
round, over a network of 512 hosts and one of 4,096; and a program that reads a million rows of strings. Seconds from start to
exit:

| Program and input | Machine | `cpu` | `cores` | `metal` | `opencl` | `cuda` | `cuda:1` | `ane` | `xpu` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `exposure.kl1`, 10 rounds, small | M4 Max | 0.029 | 0.023 | 0.139 | | | | | 0.023 |
| | Linux | 0.170 | 0.066 | | | 0.418 | | | 0.067 |
| | Windows | 0.247 | 0.095 | | | 0.368 | 0.363 | | 0.094 |
| `exposure.kl1`, 5 rounds, large | M4 Max | | 0.319 | 0.446 | | | | | 0.320 |
| | Linux | | 0.879 | | | 1.249 | | | 0.884 |
| | Windows | | 0.993 | | | 1.162 | 1.171 | | 1.003 |
| a table of 1,000,000 facts | M4 Max | 0.130 | 0.126 | | | | | | |
| | Linux | 0.397 | 0.391 | | | | | | |
| | Windows | 0.345 | 0.342 | | | | | | |

**Questions about a relation that changes**: a task holds a graph as a set, adds a link in every round and asks about the new graph,
as `examples/knowledge/reachability.kl1` does. Only what a question asks for is computed, since `1.0.0-beta.14` that is not computed anew but corrected where the new link touches it, and since
`1.0.0-beta.15` the new set shares all but some hundred elements with the last one; since `1.0.0-beta.16` a large answer is made from the last one, too. In milliseconds a round, the new link included, on the M4 Max with `cores` (2026-12-30, medians of three runs of
some hundred or thousand rounds). The first hundred rounds are left out: the first four graphs are computed, as nobody knows yet that others like them will follow, which takes some milliseconds each.

| Asked in every round | 10,000 links, 5,000 nodes | 100,000 links, 100,000 nodes |
| --- | ---: | ---: |
| nothing: the link alone | | 0.001 |
| the direct neighbours of a node | 0.009 | 0.020 |
| every node that it reaches | 0.080 | 0.027 |
| every node that reaches it | 0.071 | 0.025 |
| what a node reaches, for 10 nodes one after the other | 0.59 | 0.14 |
| the same for 100 nodes | 4.7 | |

Mostly a question goes to a rule above the recursion, as `exposed(X) :- reach(X, Y), sensitive(Y)`, and only what this rule reads of the recursion is computed:

| Asked in every round | 10,000 links, 5,000 nodes | 10,000 links, 10,000 nodes | 100,000 links, 100,000 nodes |
| --- | ---: | ---: | ---: |
| which nodes reach one of five sensitive ones | 0.009 | 0.010 | 0.012 |
| whether a given node does | 0.087 | 0.027 | 0.027 |
| which nodes one of three others reaches | 0.086 | 0.058 | 0.042 |
| the first and the third | 0.095 | 0.067 | 0.052 |

With twice as many links as nodes most nodes reach most others, so the answers of the first column have thousands of rows; only what comes and goes is touched of them. All pairs of nodes two links apart, 20,000 rows
of 10,000 links, take 0.012 ms a round, and 400,000 rows of 200,000 links 0.077 ms. It hardly matters how many sensitive nodes there are: with 1,000 of them the first question takes 0.009 ms, too, and asked once, without
a graph before it, under 1 ms with 10,000 nodes and 20,000 links and 7 ms with ten times as many. `exposure.kl1` with 8,000 hosts and 4,000 rules, of which one changes in every round, takes 2.2 ms a round.

**Predicates that call each other**: the points-to analysis that [Graspan](https://aftabhussain.github.io/documents/pubs/asplos17-graspan.pdf) runs over large programs, here over made-up ones. `vf` is where values flow, `ma` which places in memory are
the same, `va` which values are:

```text
vf(X, Y) :- assign(X, Y).      vf(X, Y) :- assign(X, Z), ma(Z, Y).      vf(X, Y) :- vf(X, Z), vf(Z, Y).
ma(X, W) :- dereference(Y, X), va(Y, Z), dereference(Z, W).
va(X, Y) :- vf(Z, X), vf(Z, Y).      va(X, Y) :- vf(Z, X), ma(Z, W), vf(W, Y).
```

and `vf(X, X)` and `ma(X, X)` for each variable that is assigned or assigned from. With `1.0.0-beta.17`, which evaluates it row by row, on the M4 Max with `cores` (2026-12-31, medians of five; from start to exit, the tables read from files):

| Variables, assignments, dereferences | Pairs in the three | From start to exit | Memory |
| --- | ---: | ---: | ---: |
| 8,000, 6,400, 2,400 | 182,000 | 0.02 s | 36 MiB |
| 30,000, 24,000, 9,000 | 671,000 | 0.04 s | 99 MiB |
| 200,000, 160,000, 60,000 | 4.7 million | 0.20 s | 544 MiB |
| 30,000, 30,000, 12,000 | 6.1 million | 0.15 s | 337 MiB |

**Recursions of any form**: the points-to analysis after Andersen with fields, `examples/knowledge/points-to.kl1`, whose predicate `hpt` has three arguments, over made-up programs. With `1.0.0-beta.18`, which evaluates it by indices, on the M4 Max with `cores` (2026-12-31, medians of
five; from start to exit):

| Variables | Rows | From start to exit | Memory |
| --- | ---: | ---: | ---: |
| 2,000 that share much | 2.1 million | 0.13 s | 173 MiB |
| 100,000 with many loads and stores | 0.7 million | 0.14 s | 212 MiB |
| 1,000,000 | 1.4 million | 0.36 s | 906 MiB |
| 4,000,000 | 5.7 million | 1.45 s | 3,757 MiB |

**Rules without recursion**: who shares a label with whom, `shares(X, Z) :- has(X, L), has(Z, L)`, which finds a pair once for each label in common, and the same with a weight from 0 to 2 at each link, once with the sum of the two weights and once with both of them. On the M4 Max with `cores` (2026-12-31, medians of five; from start to exit), the first two rows with `1.0.0-beta.19` and the others with `1.0.0-beta.21`, which evaluate them by indices:

| Program | Pairs | Rows | From start to exit | Memory |
| --- | ---: | ---: | ---: | ---: |
| 3,000 nodes, 200 labels, 300,000 links | 279 million | 9.0 million | 0.63 s | 836 MiB |
| with 1,000 labels | 82 million | 9.0 million | 0.33 s | 845 MiB |
| 2,000 nodes with 45 of 50 labels each, the sum of the weights | 162 million | 19.9 million | 0.70 s | 1,838 MiB |
| with both weights | 162 million | 35.7 million | 1.24 s | 4,234 MiB |

**Questions to a set that a task holds**: a chain of links, one link more in each round, and what a node near its end reaches. `tabled all` with `1.0.0-beta.21` on the M4 Max with `cores` (2026-12-31, medians of five; from start to exit): a thousand rounds over 64 links take 0.13 s, 60 rounds over 256 links and 6 rounds over 1,024 links 0.02 s each. `@gpu all` takes as long.

**Large tables and relations**: the questions of the [comparison with Soufflé](../../public-data/souffle/README.md), with `1.0.0-beta.22` and with `1.0.0-beta.23`, which keeps tables by columns, keeps only the relations that a query can read, and holds
nothing longer than it is needed. On the M4 Max with `cores` (2026-12-31, medians of five, the two in turn; from start to exit, and the most memory resident at one time):

| Question | Rows | `1.0.0-beta.22` | `1.0.0-beta.23` |
| --- | ---: | ---: | ---: |
| points-to analysis, httpd | 325 million | 1.92 s, 11,288 MiB | 1.73 s, 5,463 MiB |
| points-to analysis, PostgreSQL | 317 million | 3.29 s, 13,428 MiB | 2.95 s, 6,480 MiB |
| points-to analysis, Linux | 50 million | 3.39 s, 9,496 MiB | 3.07 s, 7,347 MiB |
| a medical ontology (`galen`) | 24 million | 5.54 s, 2,780 MiB | 3.74 s, 2,131 MiB |
| the packages of Ubuntu | 10.7 million | 0.68 s, 1,570 MiB | 0.68 s, 1,349 MiB |
| closure of a random graph, 20,000 nodes | 400 million | 0.44 s, 10,992 MiB | 0.23 s, 4,771 MiB |
| same generation in it | 400 million | 0.58 s, 11,828 MiB | 0.40 s, 5,605 MiB |

The times of `galen` with `1.0.0-beta.22` lay between 3.7 and 5.8 s, so little of its difference may be due to the version. In the analysis of Linux the most memory is taken by a round of joins before the recursion goes row by row, which is as it was. The programs ask for
the numbers of rows only; one that asks for the rows holds them. With `metal` the memory fell by 14 to 40 %. The two small questions, `hmmer` and `lubm`, took as long as before.

On the Linux machine, in the same way with all 128 threads (2027-01-01), the memory fell by 16 to 50 % with `cores` and by 22 to 60 % with `cuda`, and the times by up to 43 %: that of the closure from 0.43 to 0.24 s and that of the analysis of Linux from 4.90 to 3.80 s. The last one took 3,889 MiB there and 7,347 on the Mac, probably because macOS keeps longer what a program has given back; we have not looked into it.

Depth-first search over tables of a million rows from a file, which reads the columns too, became about twice as fast, most of it because less has to be made when the file is read: 0.145 to 0.071 s for one pass over all rows, 0.319 to 0.118 s for twelve, and 0.273 to 0.134 s where
the rows have a string and a constant. On the Linux machine: 0.340 to 0.084 s, 0.763 to 0.141 s and 0.483 to 0.264 s.

**Beside another engine**: [`public-data/souffle`](../../public-data/souffle/README.md) has the same questions for StreamLog and Soufflé on one machine, with the scripts to repeat it.

**Recursions that find most rows many times**: the same questions with `1.0.0-beta.23` and with `1.0.0-beta.24`, which asks a sample before it makes a large join, and uses all threads for what follows. On the Linux machine with all 128 threads (2027-01-01, medians of five, the two in turn; from start to exit, and the most memory resident at one time; that of the graphics card is not counted):

| Question | `cores`, `1.0.0-beta.23` | `cores`, `1.0.0-beta.24` | `cuda`, `1.0.0-beta.23` | `cuda`, `1.0.0-beta.24` |
| --- | ---: | ---: | ---: | ---: |
| points-to analysis, httpd | 2.03 s, 5,655 MiB | 1.83 s, 5,447 MiB | 9.68 s, 4,003 MiB | 2.65 s, 6,278 MiB |
| points-to analysis, PostgreSQL | 3.64 s, 6,293 MiB | 2.82 s, 6,166 MiB | 9.11 s, 4,063 MiB | 3.61 s, 7,112 MiB |
| points-to analysis, Linux | 3.80 s, 3,889 MiB | 2.79 s, 2,855 MiB | 2.90 s, 2,134 MiB | 2.95 s, 2,981 MiB |
| a medical ontology (`galen`) | 2.30 s, 2,545 MiB | 2.13 s, 2,540 MiB | 4.20 s, 2,313 MiB | 2.39 s, 2,815 MiB |
| the packages of Ubuntu | 0.92 s, 692 MiB | 0.58 s, 664 MiB | 0.82 s, 842 MiB | 0.82 s, 873 MiB |

Most of these times is not the evaluation but what is before and after it, above all the reading of the tables. The evaluation alone took, in the order of the rows, 1.30, 2.33, 2.14, 1.92 and 0.65 s with `cores` before and 0.99, 1.35, 0.90, 1.69 and 0.30 s now; with `cuda` 8.69, 7.75, 0.98, 3.62 and 0.30 s before and 0.98, 1.36, 0.87, 1.70 and 0.30 s now.
**What it costs**: with `cuda` the computer's own memory holds the rows now, 22 to 75 % more of it in the first four questions. Small recursions over a large table, which gain nothing by it, were 4 to 6 % slower with `cores` (two predicates that call each other, from one start over ten million links: 0.355 s for the evaluation instead of 0.336, and 0.506 instead of 0.487). The closure and the same generation, `hmmer` and `lubm` took as long as before, within 6 %.

Two recursions of that kind from a hundred starts over two million links show both sides. With `cores` they took 7.70 and 8.03 s for the evaluation, and take 1.54 and 1.45 s now. With `cuda` the joins are the better way for the first one, and it still takes 1.93 s; for the second one the sample led away from them, and its evaluation became shorter, 1.43 s instead of 2.36, but the whole run longer, 3.76 s instead of 3.09. Where that time goes we do not know yet.

On the M4 Max with its 16 cores, in the same way (2027-01-01):

| Question | `cores`, `1.0.0-beta.23` | `cores`, `1.0.0-beta.24` | `metal`, `1.0.0-beta.23` | `metal`, `1.0.0-beta.24` |
| --- | ---: | ---: | ---: | ---: |
| points-to analysis, httpd | 1.74 s, 5,462 MiB | 1.54 s, 5,476 MiB | 9.39 s, 7,802 MiB | 1.95 s, 9,189 MiB |
| points-to analysis, PostgreSQL | 2.96 s, 6,481 MiB | 2.32 s, 6,551 MiB | 8.67 s, 8,336 MiB | 2.69 s, 10,129 MiB |
| points-to analysis, Linux | 3.06 s, 7,342 MiB | 2.10 s, 4,723 MiB | 2.51 s, 2,643 MiB | 2.12 s, 4,613 MiB |
| a medical ontology (`galen`) | 5.46 s, 2,125 MiB | 5.34 s, 2,099 MiB | 4.93 s, 2,427 MiB | 5.21 s, 2,435 MiB |
| the packages of Ubuntu | 0.67 s, 1,349 MiB | 0.33 s, 706 MiB | 0.39 s, 816 MiB | 0.39 s, 819 MiB |

The times of `galen` overlap, so its differences say nothing. The other questions, the closure and the same generation among them, took as long as before.

**Sets that are built**: a program puts pairs into a set one after the other, first in a predicate and then in a loop of a task. For 10,000 pairs that takes 0.015 s from start to exit and 12 MiB, for
50,000 pairs 0.037 s and 25 MiB.

**Arithmetic**: one task sums a thousand consecutive integers from a start, 300 times, by a pure predicate; each number
costs a call, two comparisons and two additions, and in the second column of each machine also the square of the number.
An integer of up to 61 bits stands in the cell of its variable; a larger one is kept apart from it, and beyond 64 bits as a
sign and as many words as it needs. In numbers a second, and relative to the small ones:

| Start | M4 Max | squares | Linux | squares | Windows | squares |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 67.42 M (1.00) | 57.33 M (1.00) | 47.84 M (1.00) | 39.58 M (1.00) | 55.33 M (1.00) | 54.63 M (1.00) |
| 10^30 | 4.36 M (0.06) | 3.13 M (0.05) | 2.62 M (0.05) | 1.80 M (0.05) | 2.72 M (0.05) | 2.02 M (0.04) |
| 10^100 | 4.09 M (0.06) | 2.71 M (0.05) | 2.58 M (0.05) | 1.64 M (0.04) | 2.68 M (0.05) | 1.80 M (0.03) |
| 10^1000 | 2.76 M (0.04) | 0.54 M (0.01) | 1.81 M (0.04) | 0.45 M (0.01) | 2.04 M (0.04) | 0.55 M (0.01) |

Beyond the machine word a number is allocated, and computing with small ones takes a few instructions: the factor between
them is 15 to 27. After that addition grows slowly with the length of the numbers, multiplication with its square. On a device an integer is a code like every other
constant, so its size costs nothing there.
