# Whose work this rests on

Little in StreamLog is new by itself. This page names the work of others, in three groups:

- **[Built on](#built-on)**: we follow it directly, an algorithm, a design or a definition.
- **[Inspired by](#inspired-by)**: we took up an idea and went our own way.
- **[Earlier work](#earlier-work)**: others had the same or a near idea before us, and we learned of it only afterwards, or did not use it. It came first all the same.

Then come [the language itself](#the-language-itself), and the [data and programs](#data-programs-and-tools) that we use. No code of others is in this repository; the software that a build or a check uses is in
[`THIRD-PARTY-NOTICES.txt`](../THIRD-PARTY-NOTICES.txt).

Something missing, or in the wrong group? Please [say so](https://github.com/bojingler/StreamLog/issues/new/choose): it is a mistake like any other here. A first round of corrections came from an
[assessment](#how-this-page-is-checked) on 1 January 2027.

## Built on

**Relations**

- **The meaning of rules.** The least model that bulk queries compute is that of M. van Emden and R. Kowalski, [The Semantics of Predicate Logic as a Programming Language](https://doi.org/10.1145/321978.321991) (Journal of the ACM 23, 1976).
- **Negation in layers.** Stratified negation and its perfect model: K. Apt, H. Blair and A. Walker, [Towards a Theory of Declarative Knowledge](https://doi.org/10.1016/b978-0-934613-40-8.50006-3), and T. Przymusinski,
  [On the Declarative Semantics of Deductive Databases and Logic Programs](https://doi.org/10.1016/b978-0-934613-40-8.50009-9) (both 1988).
- **Semi-naive evaluation**, the known method for recursion (`datalog.rs`), as in F. Bancilhon and R. Ramakrishnan,
  [An Amateur's Introduction to Recursive Query Processing Strategies](https://minds.wisc.edu/items/f190c1ee-0ef0-4605-afec-5c700ae9bcf4) (SIGMOD 1986).
- **Relations that follow their facts** (`live.rs`, `follow.rs`). A. Gupta, I. S. Mumick and V. S. Subrahmanian, [Maintaining Views Incrementally](https://researchr.org/publication/GuptaMS93) (SIGMOD 1993): rules without recursion count the derivations
  of a row, and rules with recursion delete and rederive. And B. Motik, Y. Nenov, R. Piro and I. Horrocks,
  [Maintenance of Datalog Materialisations Revisited](https://www.cs.ox.ac.uk/boris.motik/pubs/mnph19maintenance-revisited.pdf) (Artificial Intelligence 269, 2019), which sets the known algorithms side by side and says where each is weak. Our choice among them began there.
- **Predicates that call each other, row by row** (`chains.rs`): a row of the result is put together at once, with marks for what is there and a list of it, as F. Gustavson multiplies sparse matrices,
  [Two Fast Algorithms for Sparse Matrices](https://doi.org/10.1145/355791.355796) (ACM Transactions on Mathematical Software 4, 1978).
- **Sorting on a GPU** digit by digit, with counts for each block (`kernels.rs`), as in N. Satish, M. Harris and M. Garland,
  [Designing Efficient Sorting Algorithms for Manycore GPUs](https://doi.org/10.1109/IPDPS.2009.5161005) (IPDPS 2009).

**The runtime, and classics**

- **Unification**: A. Martelli and U. Montanari, [An Efficient Unification Algorithm](https://doi.org/10.1145/357162.357169) (ACM TOPLAS 4, 1982), whose measure the proof that most general unifiers exist follows.
- **Strongly connected components** after R. Tarjan, [Depth-First Search and Linear Graph Algorithms](https://doi.org/10.1137/0201010) (SIAM Journal on Computing 1, 1972). **The division of large integers** after D. Knuth, The Art of Computer Programming, volume 2 (Algorithm D).

**Checking**

- **Errors that several implementations share** (`experiments/lowering`): the question, and the way to count such errors, of J. Knight and N. Leveson,
  [An Experimental Evaluation of the Assumption of Independence in Multiversion Programming](https://doi.org/10.1109/TSE.1986.6312924) (IEEE TSE 12, 1986), asked of agents and of a type checker.
- **The order of wake-ups** is explored with at most three preemptions, after M. Musuvathi and S. Qadeer,
  [Iterative Context Bounding for Systematic Testing of Multithreaded Programs](https://doi.org/10.1145/1250734.1250785) (PLDI 2007), through [loom](https://github.com/tokio-rs/loom).

**Applications**

- **Who may do what** (`apps/openfga`): the modeling language, the files and the meaning of both are those of [OpenFGA](https://openfga.dev/docs), which follows R. Pang and others,
  [Zanzibar: Google's Consistent, Global Authorization System](https://www.usenix.org/conference/atc19/presentation/pang) (USENIX ATC 2019). The questions between programs are those of the
  [Authorization API 1.0](https://openid.net/specs/authorization-api-1_0.html) of the OpenID Foundation (AuthZEN).

## Inspired by

**Relations**

- **Correcting what changed.** The [Backward/Forward algorithm](https://ojs.aaai.org/index.php/AAAI/article/view/9409/9268) of Motik, Nenov, Piro and Horrocks (AAAI 2015), which looks for another derivation before it deletes;
  P. Hu, B. Motik and I. Horrocks, [Optimised Maintenance of Datalog Materialisations](https://arxiv.org/abs/1711.03987) (AAAI 2018), which joins counting with both; and M. Budiu and others,
  [DBSP](https://www.vldb.org/pvldb/vol16/p1601-budiu.pdf) (PVLDB 16), a general theory of incremental queries. Where delete and rederive would delete far too much, in closures, a form of our own corrects what each key reaches
  (`walk.rs`); we don't know whether somebody has published it.
- **Computing only what a question asks for** (`restrict.rs`): magic sets, F. Bancilhon, D. Maier, Y. Sagiv and J. D. Ullman,
  [Magic Sets and Other Strange Ways to Implement Logic Programs](https://doi.org/10.1145/6012.15399) (PODS 1986). We rewrite only a few forms of recursion.
- **One search for all values, if nobody asks which one it was** (`restrict.rs`): R. Ramakrishnan, C. Beeri and R. Krishnamurthy,
  [Optimizing Existential Datalog Queries](https://doi.org/10.1145/308386.308420) (PODS 1988), who leave arguments out of a recursion that are only asked to be there. We do it for one argument, by a constant in its place.
- **Merging on a GPU** (`parallel.rs`): cutting a merge into equal parts by a search, from the merge path of O. Green, R. McColl and D. A. Bader, [GPU Merge Path](https://doi.org/10.1145/2304576.2304621) (ICS 2012).

**The runtime**

- **The engine for search** (`engine.rs`) keeps the arguments of a call in registers, undoes bindings with a trail and leaves no choice point where the first argument decides: D. H. D. Warren,
  [An Abstract Prolog Instruction Set](https://www.sri.com/publication/cyber-formal-methods-pubs/an-abstract-prolog-instruction-set/) (SRI Technical Note 309, 1983).
- **Several workers in one search** (`orpar.rs`): the or-parallel Prologs, among them Muse (K. Ali and R. Karlsson, [The Muse Approach to OR-Parallel Prolog](https://doi.org/10.1007/BF01407834), 1990) and Aurora
  (E. Lusk, D. H. D. Warren, S. Haridi and others, The Aurora Or-parallel Prolog System, 1990).
- **Work stealing** (`lanes.rs`): R. Blumofe and C. Leiserson, [Scheduling Multithreaded Computations by Work Stealing](https://doi.org/10.1145/324133.324234) (Journal of the ACM 46, 1999).
- **Large sets share their pieces** (`sets.rs`): that a change makes anew only what it touches, and every version stays as it was, is in J. Driscoll, N. Sarnak, D. Sleator and R. Tarjan,
  [Making Data Structures Persistent](https://www.cs.cmu.edu/~sleator/papers/Persistence.htm) (Journal of Computer and System Sciences 38, 1989); that ordered elements lie in pieces, which are cut and joined as they grow and shrink, in
  R. Bayer and E. McCreight, [Organization and Maintenance of Large Ordered Indexes](https://doi.org/10.1007/BF00288683) (Acta Informatica 1, 1972), the B-tree. Ours has one level of pieces.

**Checking**

- **The same program written by several agents**: J. Ron, B. Baudry and M. Monperrus, [N-Version Programming with Coding Agents](https://arxiv.org/abs/2606.20158) (2026); and for the control that does not get the specification, O. Grynets,
  D. Kostetskyi and V. Lyashkevych, [Measuring What a Specification Determines](https://arxiv.org/abs/2608.19475) (2026).
- **A proven judge** of single runs (`proofs/StreamLog/Run.lean`), and of bulk answers, which is planned: M. Rinard, [Testing, Credible Compilation, and Verification in the Axon Verified Compiler](https://arxiv.org/abs/2605.01660) (2026), whose theorem is about a program that runs; and J. Tantow, L. Gerlach, S. Mennicke
  and M. Krötzsch, [Verifying Datalog Reasoning with Lean](https://doi.org/10.4230/LIPIcs.ITP.2025.36) (ITP 2025), who check the results of an engine with a checker that is proven.

## Earlier work

**The language**

- **A promise is kept exactly once, and the checker sees to it before the run.** O. Rau, C. Voss and V. Sarkar, [Linear Promises: Towards Safer Concurrent Programming](https://doi.org/10.4230/LIPIcs.ECOOP.2021.13) (ECOOP 2021), have a linear type system that guarantees
  one write to each promise, which is the heart of ours. Until 1.0.0-beta.25 this page named only the work before it, which finds at run time the promises that are not kept:
  C. Voss and V. Sarkar, [An Ownership Policy and Deadlock Detector for Promises](https://doi.org/10.1145/3437801.3441616) (PPoPP 2021). Linear types that exclude a second binding of a future are in J. Niehren, J. Schwinghammer and G. Smolka,
  [A Concurrent Lambda Calculus with Futures](https://doi.org/10.1016/j.tcs.2006.08.016) (Theoretical Computer Science 364, 2006).
- **A concurrent logic language today, made with an AI from a formal specification.** E. Shapiro, [GLP: A Grassroots, Multiagent, Concurrent, Logic Programming Language for AI](https://arxiv.org/abs/2510.15747) (2025), and
  [Implementing Grassroots Logic Programs with Multiagent Transition Systems and AI](https://arxiv.org/abs/2602.06934) (2026), by one of the founders of the field. Its variables come in pairs, of which one writes once and the other reads once.
- **Datalog, channels and structured concurrency in one language**: M. Madsen and O. Lhoták, [Flix: A Design for Language-Integrated Datalog](https://doi.org/10.1145/3763126) (OOPSLA 2025).

**Relations**

- **Closures as products of bit matrices** (`matrix.rs`): S. Warshall, [A Theorem on Boolean Matrices](https://doi.org/10.1145/321105.321107) (Journal of the ACM 9, 1962), and H. S. Warren,
  [A Modification of Warshall's Algorithm for the Transitive Closure of Binary Relations](https://doi.org/10.1145/360715.360746) (Communications of the ACM 18, 1975). For Datalog, and for the same two questions as ours, Z. Fan, J. Zhu, Z. Zhang, A. Albarghouthi, P. Koutris and J. Patel,
  [Scaling-Up In-Memory Datalog Processing](https://arxiv.org/abs/1812.03975) (PVLDB 12, 2019), the paper on RecStep.
- **Recursions by indices and a set of the rows** (`lookups.rs`): Soufflé evaluates this way with B-trees and finds the fewest indices that serve all looks, P. Subotić, H. Jordan, L. Chang, A. Fekete and B. Scholz,
  [Automatic Index Selection for Large-Scale Datalog Computation](https://souffle-lang.github.io/vldb19.html) (PVLDB 12, 2018).
- **Why a row holds** (`explain.rs`): D. Zhao, P. Subotić and B. Scholz, [Debugging Large-scale Datalog: A Scalable Provenance Evaluation Strategy](https://doi.org/10.1145/3379446) (ACM TOPLAS 42, 2020), who explain rows in Soufflé by proof trees of least
  height, as `streamlog explain` does.
- **Points-to analysis as edges added to a graph**: K. Wang, A. Hussain, Z. Zuo, G. Xu and A. Amiri Sani, [Graspan](https://aftabhussain.github.io/documents/pubs/asplos17-graspan.pdf) (ASPLOS 2017).

**The runtime**

- **A set that nobody reads any more becomes the next one** (`sole.rs`, `sets.rs`) is in the very line that StreamLog continues. The implementations of KL1 marked references that could be reused at once:
  T. Chikayama and Y. Kimura, [Multiple Reference Management in Flat GHC](https://bibtex.github.io/ICLP-1987-ChikayamaK87.html) (ICLP 1987). For functional languages it is in S. Ullrich and L. de Moura,
  [Counting Immutable Beans](https://arxiv.org/abs/1908.05647) (IFL 2019), and in A. Reinking, N. Xie, L. de Moura and D. Leijen,
  [Perceus](https://www.microsoft.com/en-us/research/publication/perceus-garbage-free-reference-counting-with-reuse-2/) (PLDI 2021).

**Checking**

- **Proofs about a model, and random tests of the program against it**: C. Disselkoen and others, [How We Built Cedar: A Verification-Guided Approach](https://arxiv.org/abs/2407.01688) (2024). It is the nearest precedent of how StreamLog is made, and a step ahead: there the model that
  the proofs are about is the one that the program is tested against. Here they are still two, joined by the checker of runs.
- **Runs of a program held against its formal model** (`proofs/Run/Traces.lean`): H. Cirstea, M. Kuppe, B. Loillier and S. Merz, [Validating Traces of Distributed Programs Against TLA+ Specifications](https://arxiv.org/abs/2404.16075) (SEFM 2024). There a model checker looks for the steps between what was
  recorded; here `streamlog replay` does, and a checker that is proven goes over them.
- **A small checker that is trusted, and a large program that need not be**: R. McConnell, K. Mehlhorn, S. Näher and P. Schweitzer, [Certifying Algorithms](https://doi.org/10.1016/j.cosrev.2010.09.009) (Computer Science Review 5, 2011), who tell the history of the idea.

## The language itself

The specification names no sources. Its line is stated: **KL1**, the kernel language of Japan's Fifth Generation project, K. Ueda and T. Chikayama,
[Design of the Kernel Language for the Parallel Inference Machine](https://www.uedalab.jp/AITEC_ICOT_ARCHIVES/ICOT/Museum/TRTM/TR/tr0589.html) (ICOT TR-589, 1990), from which come the names, the look of the second syntax, and the programme of reasoning,
coordinating and knowing; and with it K. Ueda's [Guarded Horn Clauses](https://doi.org/10.1007/3-540-16479-0_17) (1986). More of its sources are in the [roadmap](../ROADMAP.md#sources).

These works are nearest to other parts of it. In which of the three groups each belongs, only the specification's author can say, and has not said yet:

- **Modes**: K. Ueda and M. Morita, [Moded Flat GHC and Its Message-Oriented Implementation Technique](https://www.ueda.info.waseda.ac.jp/~ueda/pub/ngc94.pdf) (New Generation Computing 13, 1994); Z. Somogyi, F. Henderson and T. Conway,
  [The Execution Algorithm of Mercury](https://doi.org/10.1016/s0743-1066(96)00068-4) (Journal of Logic Programming 29, 1996).
- **Search closed inside a concurrent program**: S. Janson and S. Haridi, Programming Paradigms of the Andorra Kernel Language (1991); C. Schulte and G. Smolka,
  [Encapsulated Search in Higher-order Concurrent Constraint Programming](https://www.ps.uni-saarland.de/Publications/documents/SS_ilps94.pdf) (1994), for Oz.
- **Futures and promises**: R. Halstead, [Multilisp](https://doi.org/10.1145/4472.4478) (ACM TOPLAS 7, 1985); B. Liskov and L. Shrira,
  [Promises: Linguistic Support for Efficient Asynchronous Procedure Calls in Distributed Systems](https://doi.org/10.1145/53990.54016) (PLDI 1988).
- **Groups of tasks that report how they ended**: the *shoen* of KL1, and the supervisors of Erlang, J. Armstrong, Making Reliable Distributed Systems in the Presence of Software Errors (PhD thesis, KTH Stockholm, 2003).

## Data, programs and tools

- **The questions and graphs of our tables** on public graphs are those of Y. Sun, A. R. Shovon, T. Gilray, K. Micinski and S. Kumar, [Optimizing Datalog for the GPU](https://arxiv.org/abs/2311.02206) (ASPLOS 2025), the paper on GPUlog, and so are the numbers given there for
  GPUlog and Soufflé. Those of SRDatalog are from Y. Sun, K. Qi, T. Gilray, S. Kumar and K. Micinski, [Scaling Worst-Case Optimal Datalog to GPUs](https://arxiv.org/abs/2604.20073) (2026). The graphs come from J. Leskovec and A. Krevl,
  [SNAP Datasets](https://snap.stanford.edu/data/) (2014), and from the [SuiteSparse Matrix Collection](https://sparse.tamu.edu/).
- **The comparison with Soufflé** (`public-data/souffle`) uses two programs of [Soufflé](https://github.com/souffle-lang/souffle) 2.5 (UPL 1.0), `hmmer` and `lubm`, the latter ported by A. Potter from the
  [Lehigh University Benchmark](http://swat.cse.lehigh.edu/projects/lubm/), and rules and facts from the [artifact](https://github.com/flowlog-rs/vldb26-artifact) (Apache-2.0) of H. Zhao, Z. Yu, S. Rao, S. Frisk, Z. Fan and P. Koutris,
  [FlowLog: Efficient and Extensible Datalog via Incrementality](https://doi.org/10.14778/3778092.3778098) (PVLDB 19, 2025). The translator (`tools/from-souffle.py`) was tried on Soufflé's own test programs, which are not part of this repository.
- **The points-to analysis that we time** is that of L. O. Andersen,
  [Program Analysis and Specialization for the C Programming Language](https://www.cmi.ac.in/~madhavan/courses/program-analysis-2014/papers/andersen-thesis94.pdf) (PhD thesis, DIKU, 1994), with fields.
- **The applications** were held against OpenFGA's [sample stores](https://github.com/openfga/sample-stores) (Apache-2.0), and against the recorded runs of E. Debenedetti and others,
  [AgentDojo: A Dynamic Environment to Evaluate Prompt Injection Attacks and Defenses for LLM Agents](https://arxiv.org/abs/2406.13352) (NeurIPS 2024; [MIT](https://github.com/ethz-spylab/agentdojo)). Neither is part of this repository.
- **A second reference machine** (`experiments/outside-check/luna6`), against which ours is held, was written from the specification by OpenAI's [Codex](https://github.com/openai/codex) with the model GPT-6-Luna.
- **The proofs** are written in [Lean 4](https://lean-lang.org/), and the interleavings of threads are explored by [loom](https://github.com/tokio-rs/loom).

## How this page is checked

Work of others is entered in the same change that uses it ([`CONTRIBUTING.md`](../CONTRIBUTING.md)). Before `1.0.0-beta.26` an AI agent that had been told nothing of the project read the repository and named what was missing or wrong: *Linear Promises*, GLP, Cedar's method, the origins of the
closure by bit matrices, and several works that only the [white paper](white-paper.md) named. We checked each at its source and followed all of it. No expert of these fields has looked at this page yet.
