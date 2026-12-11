# Example programs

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
printf 'given %s\n' 530070000 600195000 098000060 800060003 400803001 \
  700020006 060000280 000419005 000080079 | streamlog run examples/sudoku.kl1
```

Since `0.1.13` they use patterns and clause sets ([`docs/syntax.md`](../docs/syntax.md),
*Patterns and clause sets*): a predicate takes a list apart in its head
(`app([H | T], M, [H | U])`), a variable twice in a head tests equality
(`nation_of(H, H, _, _, _, _, english)` in the zebra puzzle), and a procedure has one
clause per kind of message, with a guard where the kind alone does not decide
(`serve(withdraw(N, C), In, B) :- N =< B | …` in the bank). `streamlog fmt <file> --expand`
shows the equations and the chain of `if`s they stand for. No example has a warning from
`streamlog check`.
