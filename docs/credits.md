# Whose work this rests on

Little in StreamLog is new by itself. This page names the work of others: *built on* where we follow it directly, *inspired by*
where we took up an idea and went our own way, and *earlier work* where we learned only afterwards that others had published it.
Methods from the textbooks are named with a source. No code of others is in this repository; the software that a build or a check uses is in
[`THIRD-PARTY-NOTICES.txt`](../THIRD-PARTY-NOTICES.txt).

Something missing, or credited wrongly? Please [say so](https://github.com/bojingler/StreamLog/issues/new/choose): it is a mistake like any
other here.

## The language

- **KL1 and its machines.** The names, the look of the second syntax, clauses that guard and commit, and the programme of reasoning, coordinating and knowing come from ICOT's
  Fifth Generation project: K. Ueda and T. Chikayama,
  [Design of the Kernel Language for the Parallel Inference Machine](https://www.uedalab.jp/AITEC_ICOT_ARCHIVES/ICOT/Museum/TRTM/TR/tr0589.html) (ICOT TR-589, 1990). More of its
  sources are in the [roadmap](../ROADMAP.md#sources).
- **Modes for a concurrent logic language.** K. Ueda and M. Morita, [Moded Flat GHC and Its Message-Oriented Implementation Technique](https://www.ueda.info.waseda.ac.jp/~ueda/pub/ngc94.pdf)
  (New Generation Computing 13, 1994).
- **Search closed inside a concurrent program.** S. Janson and S. Haridi, Programming Paradigms of the Andorra Kernel Language (1991); C. Schulte and G. Smolka,
  [Encapsulated Search in Higher-order Concurrent Constraint Programming](https://www.ps.uni-saarland.de/Publications/documents/SS_ilps94.pdf) (1994), for Oz.
- **One owner for each promise.** Earlier work: C. Voss and V. Sarkar, [An Ownership Policy and Deadlock Detector for Promises](https://doi.org/10.1145/3437801.3441616) (PPoPP 2021), who give each promise an owning task and
  find at run time those that are not kept; here the checker does it before the run.
- **What rules mean.** The least model that bulk queries compute is that of M. van Emden and R. Kowalski, The Semantics of Predicate Logic as a Programming Language (Journal of the
  ACM, 1976).

## Relations that follow their facts

When a set changes by a few elements, what was computed for the one before is corrected ([*From one set to the next*](implementation/device-contract.md), `live.rs`, `walk.rs`, `follow.rs`).

- **Built on:** B. Motik, Y. Nenov, R. Piro and I. Horrocks,
  [Maintenance of Datalog Materialisations Revisited](https://www.cs.ox.ac.uk/boris.motik/pubs/mnph19maintenance-revisited.pdf) (Artificial Intelligence 269, 2019). It sets the known algorithms side by side,
  counting, delete and rederive, and backward/forward, for rules with recursion and stratified negation, and says where each is weak. Our choice among them began there.
- **Built on:** A. Gupta, I. S. Mumick and V. S. Subrahmanian, [Maintaining Views Incrementally](https://researchr.org/publication/GuptaMS93) (SIGMOD 1993). Both ways that `live.rs` takes are
  theirs: rules without recursion count the derivations of a row, and rules with recursion delete and rederive.
- **Inspired by:** the [Backward/Forward algorithm](https://ojs.aaai.org/index.php/AAAI/article/view/9409/9268) of Motik, Nenov, Piro and Horrocks (AAAI 2015), which looks for another derivation before it deletes;
  P. Hu, B. Motik and I. Horrocks, [Optimised Maintenance of Datalog Materialisations](https://arxiv.org/abs/1711.03987) (AAAI 2018), which joins counting with both; and M. Budiu and others,
  [DBSP](https://www.vldb.org/pvldb/vol16/p1601-budiu.pdf) (PVLDB 16), a general theory of incremental queries. We follow none of the three directly. Where delete and rederive would delete far too much, in
  closures, a form of our own corrects what each key reaches (`walk.rs`); we don't know whether somebody has published it.

## Bulk queries

- **Semi-naive evaluation**, the known method for recursion, as in F. Bancilhon and R. Ramakrishnan,
  [An Amateur's Introduction to Recursive Query Processing Strategies](https://minds.wisc.edu/items/f190c1ee-0ef0-4605-afec-5c700ae9bcf4) (SIGMOD 1986).
- **Computing only what a question asks for** (`restrict.rs`): inspired by magic sets, F. Bancilhon, D. Maier, Y. Sagiv and J. D. Ullman,
  [Magic Sets and Other Strange Ways to Implement Logic Programs](https://doi.org/10.1145/6012.15399) (PODS 1986). We rewrite only a few forms of recursion.
- **One search for all values, if nobody asks which one it was** (`restrict.rs`): inspired by R. Ramakrishnan, C. Beeri and R. Krishnamurthy,
  [Optimizing Existential Datalog Queries](https://doi.org/10.1145/308386.308420) (PODS 1988), who leave arguments out of a recursion that are only asked to be there. We do it for one argument, by a constant in its place.
- **Closures and the same generation as products of bit matrices** (`matrix.rs`): earlier work on the same two questions is by Z. Fan, J. Zhu, Z. Zhang, A. Albarghouthi, P. Koutris and J. Patel,
  [Scaling-Up In-Memory Datalog Processing: Observations and Techniques](https://arxiv.org/abs/1812.03975) (PVLDB 12, 2019), the paper on RecStep.
- **Predicates that call each other, row by row** (`chains.rs`): a row of the result is put together at once, with marks for what is there and a list of it, as F. Gustavson multiplies sparse matrices,
  [Two Fast Algorithms for Sparse Matrices](https://doi.org/10.1145/355791.355796) (ACM Transactions on Mathematical Software 4, 1978). Earlier work on the points-to analysis that we time is by K. Wang, A. Hussain,
  Z. Zuo, G. Xu and A. Amiri Sani, [Graspan](https://aftabhussain.github.io/documents/pubs/asplos17-graspan.pdf) (ASPLOS 2017), who add the edges to a graph on a disk.
- **Recursions by indices and a set of the rows** (`lookups.rs`): earlier work is Soufflé, which evaluates this way with B-trees and finds the fewest indices that serve all looks, P. Subotić, H. Jordan, L. Chang, A. Fekete and B. Scholz,
  [Automatic Index Selection for Large-Scale Datalog Computation](https://souffle-lang.github.io/vldb19.html) (PVLDB 12, 2018). The analysis that we time is that of L. O. Andersen,
  [Program Analysis and Specialization for the C Programming Language](https://www.cmi.ac.in/~madhavan/courses/program-analysis-2014/papers/andersen-thesis94.pdf) (PhD thesis, DIKU, 1994), with fields.
- **Why a row holds** (`explain.rs`): earlier work is by D. Zhao, P. Subotić and B. Scholz,
  [Debugging Large-scale Datalog: A Scalable Provenance Evaluation Strategy](https://doi.org/10.1145/3379446) (ACM TOPLAS 42, 2020), who explain rows in Soufflé by proof trees of least height, as `streamlog explain` does.
- **Datalog on a GPU.** The questions and graphs of our table are those of Y. Sun, A. R. Shovon, T. Gilray, K. Micinski and S. Kumar,
  [Optimizing Datalog for the GPU](https://arxiv.org/abs/2311.02206) (ASPLOS 2025), the paper on GPUlog, and so are the numbers given there for GPUlog and Soufflé. SRDatalog is from Y. Sun, K. Qi, T. Gilray, S. Kumar and K. Micinski,
  [Scaling Worst-Case Optimal Datalog to GPUs](https://arxiv.org/abs/2604.20073) (2026).
- **Merging and sorting on a GPU** (`kernels.rs`, `parallel.rs`): to cut a merge into equal parts by a search is inspired by the merge path of O. Green, R. McColl and D. A. Bader,
  [GPU Merge Path](https://doi.org/10.1145/2304576.2304621) (ICS 2012); to sort digit by digit with counts for each block is the known method, as in N. Satish, M. Harris and M. Garland,
  [Designing Efficient Sorting Algorithms for Manycore GPUs](https://doi.org/10.1109/IPDPS.2009.5161005) (IPDPS 2009).
- **The graphs** are from J. Leskovec and A. Krevl, [SNAP Datasets: Stanford Large Network Dataset Collection](https://snap.stanford.edu/data/) (2014), and from the
  [SuiteSparse Matrix Collection](https://sparse.tamu.edu/).

## The runtime

- **The engine for search** (`streamlog-pim/src/engine.rs`) keeps the arguments of a call in registers, undoes bindings with a trail and leaves no choice point where the first argument decides. It is
  inspired by D. H. D. Warren, [An Abstract Prolog Instruction Set](https://www.sri.com/publication/cyber-formal-methods-pubs/an-abstract-prolog-instruction-set/) (SRI Technical Note 309, 1983).
- **Several workers in one search** (`orpar.rs`): inspired by the or-parallel Prologs, among them Muse (K. Ali and R. Karlsson,
  [The Muse Approach to OR-Parallel Prolog](https://doi.org/10.1007/BF01407834), 1990) and Aurora (E. Lusk, D. H. D. Warren, S. Haridi and others, The Aurora Or-parallel Prolog System, 1990).
- **Work stealing** (`lanes.rs`): inspired by R. Blumofe and C. Leiserson, Scheduling Multithreaded Computations by Work Stealing (Journal of the ACM, 1999).
- **A set that nobody reads any more becomes the next one** (`sole.rs`, `sets.rs`): earlier work is in the very line that StreamLog continues. The implementations of KL1 marked references that could be reused at once:
  T. Chikayama and Y. Kimura, [Multiple Reference Management in Flat GHC](https://bibtex.github.io/ICLP-1987-ChikayamaK87.html) (ICLP 1987). For functional languages it is in S. Ullrich and L. de Moura,
  [Counting Immutable Beans](https://arxiv.org/abs/1908.05647) (IFL 2019), and in A. Reinking, N. Xie, L. de Moura and D. Leijen,
  [Perceus](https://www.microsoft.com/en-us/research/publication/perceus-garbage-free-reference-counting-with-reuse-2/) (PLDI 2021).
- **Large sets share their pieces** (`sets.rs`): inspired by two classics. That a change makes anew only what it touches, and every version stays as it was, is in J. Driscoll, N. Sarnak, D. Sleator and R. Tarjan,
  [Making Data Structures Persistent](https://www.cs.cmu.edu/~sleator/papers/Persistence.htm) (Journal of Computer and System Sciences 38, 1989). That ordered elements lie in pieces, which are cut in two when they grow
  and joined when they shrink, is in R. Bayer and E. McCreight, [Organization and Maintenance of Large Ordered Indexes](https://doi.org/10.1007/BF00288683) (Acta Informatica 1, 1972), the B-tree. Ours has one level of pieces.
- **Classics:** strongly connected components after R. Tarjan (1972), and the division of large integers after D. Knuth, The Art of Computer Programming, volume 2 (Algorithm D).

## Checking it

- **The translator for Soufflé's programs** (`tools/from-souffle.py`) was tried on the test programs of [Soufflé](https://github.com/souffle-lang/souffle) 2.5 (UPL 1.0) with the results that lie beside them. They are not part of this repository.
- **The comparison with Soufflé** (`public-data/souffle`) uses two of these programs, `hmmer` and `lubm`, the latter ported by A. Potter from the
  [Lehigh University Benchmark](http://swat.cse.lehigh.edu/projects/lubm/), and rules and facts from the [artifact](https://github.com/flowlog-rs/vldb26-artifact) (Apache-2.0) of H. Zhao, Z. Yu, S. Rao, S. Frisk, Z. Fan and P. Koutris,
  [FlowLog: Efficient and Extensible Datalog via Incrementality](https://doi.org/10.14778/3778092.3778098) (PVLDB 19, 2025).
- **Three more type checkers** (`experiments/lowering`): the experiment repeats, with agents and for a type checker, the question of J. Knight and N. Leveson,
  [An Experimental Evaluation of the Assumption of Independence in Multiversion Programming](https://doi.org/10.1109/TSE.1986.6312924) (IEEE TSE 12, 1986), and counts errors together as they do. Inspired by: J. Ron, B. Baudry and M. Monperrus,
  [N-Version Programming with Coding Agents](https://arxiv.org/abs/2606.20158) (2026), who did it for the original program; and O. Grynets, D. Kostetskyi and V. Lyashkevych,
  [Measuring What a Specification Determines](https://arxiv.org/abs/2608.19475) (2026), for the control without a specification.
- **The proofs** are written in [Lean 4](https://lean-lang.org/).
- **The wake protocol** is checked with [loom](https://github.com/tokio-rs/loom), which explores the interleavings of threads.

## Applications

- **Who may do what** (`apps/openfga`): the modeling language, the files and the meaning of both are those of [OpenFGA](https://openfga.dev/docs), which follows
  R. Pang and others, [Zanzibar: Google's Consistent, Global Authorization System](https://www.usenix.org/conference/atc19/presentation/pang) (USENIX ATC 2019). The reader and the rules are written after
  OpenFGA's documents and its published grammar. The questions between programs are those of the
  [Authorization API 1.0](https://openid.net/specs/authorization-api-1_0.html) of the OpenID Foundation (AuthZEN).
