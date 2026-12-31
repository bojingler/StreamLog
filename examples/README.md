# Example programs

New to StreamLog? The [first steps](../docs/guides/first-steps.md) lead to these programs and
explain how several of them are built.

The programs that release 0.2 names (ROADMAP, *0.2 — First programs*): the classics of
logic and concurrent programming, written in StreamLog as it is. Each file states in its
`% events:` line what every run must show, with its inputs in `% input:` lines, and
`streamlog test examples` holds it to that on both machines: on the reference machine
under several schedules, and on the parallel runtime with one worker, with four, and with
turns of a single transition. The reference machine checks the typing of its state after
every transition, which takes most of its time on the searches here (SEND+MORE=MONEY,
sudoku); `streamlog test examples --no-validate` leaves that out and is many times faster.
The test suite of the command line runs them (`cargo test -p streamlog --test examples`),
and also the large sizes that the reference machine is too slow for.

| Program | What it shows |
| --- | --- |
| [`sieve.kl1`](sieve.kl1) | The sieve of Eratosthenes as a chain of filter tasks that grows by one task per prime |
| [`hamming.kl1`](hamming.kl1) | Hamming's problem, the numbers 2^i 3^j 5^k in order, merged from three streams that are tasks serving requests |
| [`quicksort.kl1`](quicksort.kl1) | Quicksort as a pure predicate, and as tasks that sort the two partitions at the same time |
| [`queens.kl1`](queens.kl1) | The N queens, every solution collected with `all`: 92 for eight |
| [`hanoi.kl1`](hanoi.kl1) | The Towers of Hanoi, each move reported as it is made |
| [`nrev.kl1`](nrev.kl1) | Naive reverse, the classic measure of logic programming systems |
| [`money.kl1`](money.kl1) | SEND + MORE = MONEY, searched column by column with the carries |
| [`zebra.kl1`](zebra.kl1) | The zebra puzzle: who drinks water, and who owns the zebra |
| [`sudoku.kl1`](sudoku.kl1) | Sudoku read from input, the cell with the fewest candidates first, candidates as a set difference |
| [`derivative.kl1`](derivative.kl1) | A symbolic derivative, simplified by rules in order of preference |
| [`hull.kl1`](hull.kl1) | The convex hull of points with rational coordinates, exactly |
| [`bank.kl1`](bank.kl1) | A bank account as a server task, with clients that deposit at the same time |
| [`ring.kl1`](ring.kl1) | A ring of tasks passing a token round |
| [`circuit.kl1`](circuit.kl1) | A discrete-event simulation of a full adder: gates are tasks that consult truth and delay tables, a rule over the connections says which wires to report, a scheduler keeps the events in time order, and the zero-width glitch of transport delays shows (0.4, *Programs that must run*) |
| [`hub.kl1`](hub.kl1) | A publish and subscribe hub: each delivery in a group of its own (v0.13), so a subscriber that left is dropped and the hub goes on; the end of each stream tells the subscribers to report (0.4, *Programs that must run*) |
| [`workflow.kl1`](workflow.kl1) | A trip booked in steps as a group (v0.13) with a deadline from a cancellable alarm of the host, and a compensation when the deadline passes (0.4, *Programs that must run*) |
| [`pipeline.kl1`](pipeline.kl1) | Three stages over bounded mailboxes: the slow consumer holds the producer back, and `run --counters` shows the waits (0.4, *Programs that must run*) |
| [`soak.kl1`](soak.kl1) | The hub of `hub.kl1` run afresh round after round, with a beat every 10,000 rounds: the program of the run of several days before `0.4.0`: 473 million rounds in 72 hours, the memory flat after the first three (ROADMAP *Decided* 39) |
| [`kv-server.kl1`](kv-server.kl1) | A key-value server on TCP under a supervisor: a worker for each connection in a group of its own, the store outside all of them, so a `put` that was answered is there whatever becomes of its worker. `kill?3` on standard input makes worker 3 fail; the test suite does that at random moments while eight clients are at work (`crates/streamlog/tests/servers.rs`). Its own test has clients of its own and needs no network (0.4, *Programs that must run*) |
| [`tree.kl1`](tree.kl1) | A tree of tasks that sums its leaves: a million tasks for 500,000 leaves |

Programs that read their size from the environment can be run at any size:

```
echo "limit 1000" | streamlog run examples/sieve.kl1
printf 'size 8\nsize 10\n' | streamlog run examples/queens.kl1
echo "leaves 500000" | streamlog run examples/tree.kl1
```

Sudoku reads its puzzle, nine rows of nine digits with 0 for an empty cell. The classic
puzzle with 51 empty cells:

```
printf 'given "%s"\n' 530070000 600195000 098000060 800060003 400803001 \
  700020006 060000280 000419005 000080079 | streamlog run examples/sudoku.kl1
```

## Knowledge: rules over data in files

The programs of `knowledge/` are the first of release 0.3 (ROADMAP, *0.3 — Knowledge at
scale*): rules over tables read from files (`knowledge/data/`), evaluated bottom-up by
`tabled all` and `@gpu all`; positive rules, since 0.2.29 two with the negated calls and
aggregates of specification v0.12, and since 0.2.37 a service whose facts change while it
answers, with the links as a relation argument (v0.12 as well). Their data sets are small and mostly written by hand, so that
the results can be checked by eye; the FOAF vocabulary is public, converted from RDF/XML by
[`knowledge/tools/triples.py`](knowledge/tools/triples.py). Larger public data sets, whose
licences keep them out of the repository, are fetched by [`../public-data/`](../public-data/README.md).

| Program | What it shows |
| --- | --- |
| [`knowledge/points-to.kl1`](knowledge/points-to.kl1) | Points-to analysis after Andersen: two mutually recursive relations over the statements of a program, `pt` for variables and `hpt` for fields of objects |
| [`knowledge/rdfs.kl1`](knowledge/rdfs.kl1) | The RDFS closure of a graph of triples: sub-classes, sub-properties, domains and ranges, by the rules of [`knowledge/rdfs-rules.kl1`](knowledge/rdfs-rules.kl1), a file both RDFS programs include |
| [`knowledge/rdfs-foaf.kl1`](knowledge/rdfs-foaf.kl1) | The same rules on the FOAF vocabulary, a public data set (CC BY 1.0, [`knowledge/data/NOTICE.md`](knowledge/data/NOTICE.md)), and three statements about people: what FOAF entails about them |
| [`knowledge/vulnerable.kl1`](knowledge/vulnerable.kl1) | Which products a package with an advisory reaches through their dependencies; the dependency graph is JSON Lines |
| [`knowledge/chart.kl1`](knowledge/chart.kl1) | A chart parser (CYK) for a left-recursive grammar in Chomsky normal form: the chart is `ext(span)`, and "the dog saw a cat in a box" has two parses |
| [`knowledge/authorization.kl1`](knowledge/authorization.kl1) | An authorization check over groups and folders, with rules that deny (a negated call, specification v0.12): requests as tasks whose `@gpu all` queries meet in batches, and how many resources each user may read (`count`) |
| [`knowledge/triangles.kl1`](knowledge/triangles.kl1) | The triangles of a friendship graph, counted once however they are derived (`count` over corner triples), and per person, 0 for one in none |
| [`knowledge/agent.kl1`](knowledge/agent.kl1) | The agent of the ROADMAP's *Outlook*, with a stand-in for the model: each proposed tool call is decided by a bulk query for the reasons to refuse it, against the memberships the agent holds; an allowed call runs as a group, and a tool that fails is rolled back; a granted access becomes a membership that the next proposals are decided on. Its recorded run replays (`streamlog run --record`, `streamlog replay`) (0.4, *Programs that must run*) |
| [`knowledge/authz-service.kl1`](knowledge/authz-service.kl1) | The authorization rules as a service whose relationships change while it answers: members join and leave groups, the membership is a set value the service holds, and each check is an `@gpu all` over the rules with that set as a relation argument (0.4, *Programs that must run*) |
| [`knowledge/exposure.kl1`](knowledge/exposure.kl1) | A network exposure service whose firewall policy changes all the time: hosts in subnets, rules `allow(S, T)`, and after each change how many hosts reach the sensitive subnet (an aggregate over a closure) and what a host drawn at random reaches. Under `--device` each answer is computed on the device. It was the application of the run of several days that kept a GPU and the Neural Engine at work with its closure (ROADMAP *Decided* 40); since `1.0.0-beta.16` each question is one search |
| [`knowledge/analysis-server.kl1`](knowledge/analysis-server.kl1) | A program analysis that serves an editor on TCP: the editor reports what a file defines, uses and imports whenever it has changed, and asks what is undefined, unused, or used where; rules with negation answer from the set of facts as it is at that moment, for several editors at a time. [`knowledge/tools/facts.py`](knowledge/tools/facts.py) stands in for the editor and reads the facts of StreamLog programs: over the library and these examples it finds one undefined name, the table that `rdfs-rules.kl1` leaves to the file that includes it. The test suite plays an editor that changes a project at random (`crates/streamlog/tests/servers.rs`) (0.4, *Programs that must run*) |
| [`knowledge/reachability.kl1`](knowledge/reachability.kl1) | A reachability service whose links arrive and go as inputs while it answers: the service task holds the links as a set value and replaces it as they change, and each question is an `@gpu all` over the set it was given, a relation argument of `link` |

`streamlog explain` shows why an answer holds, and for the chart parser that is the parse
tree, with every word located at its line of the sentence's file (here of the first five
words, "the dog saw a cat"; `span(s, 0, 8)` is the whole sentence, of whose two parses it
shows the one with the shallowest derivation, the same every time):

```
$ cd examples/knowledge && streamlog explain chart.kl1 'span(s, 0, 5)'
span(s, 0, 5)                   clause 2 of span, chart.kl1:19
├─ rule(s, np, vp)              table rule, data/grammar.tsv:2
├─ span(np, 0, 2)               clause 2 of span, chart.kl1:19
│  ├─ rule(np, det, n)          table rule, data/grammar.tsv:3
│  ├─ span(det, 0, 1)           clause 1 of span, chart.kl1:18
│  │  ├─ word(0, 1, "the")      table word, data/sentence.tsv:2
│  │  └─ lex(det, "the")        table lex, data/lexicon.tsv:2
…
```

`streamlog explain points-to.kl1 'pt("x", O)'` shows how `x` comes to point to `o2`
through a load from a field, and `streamlog plan rdfs.kl1 'type_of("ex:rex", C)'` how the
closure is computed, round by round. `streamlog run vulnerable.kl1 --write
report=affected.tsv` writes the affected products to a file.

## Patterns and clause sets

Since `0.1.13` they use patterns and clause sets ([`docs/language/syntax.md`](../docs/language/syntax.md),
*Patterns and clause sets*): a predicate takes a list apart in its head
(`app([H | T], M, [H | U])`), a variable twice in a head tests equality
(`nation_of(H, H, _, _, _, _, english)` in the zebra puzzle), and a procedure has one
clause per kind of message, with a guard where the kind alone does not decide
(`serve(withdraw(N, C), In, B) :- N =< B | …` in the bank). `streamlog fmt <file> --expand`
shows the equations and the chain of `if`s they stand for. No example has a warning from
`streamlog check`.
