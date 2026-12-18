# StreamLog proofs (Lean 4)

Machine-checked proofs for §4 of `spec/foundation_specification.md`
(v0.10.1, and so v0.11). v0.11 changes nothing that the development
formalizes: names are natural numbers here, so a qualified name is a name like
any other, and no typing rule, rule of §3 or statement of §4 changed
(Appendix A of v0.11). The module headers keep naming v0.10.1, the text the
statements were checked against.
This file is the map from the specification to the development: where each
fact, lemma and theorem of §4 lives, whether it is proved, and which
hypotheses and readings the mechanization had to make explicit.

## Build

Lean 4.36.0 (`lean-toolchain`), Lean core and Std only, no Mathlib.

```
lake build                    # the root module StreamLog and everything it imports
lake build StreamLog.Open     # the statements that are formulated and not proved
```

State of the build (2026-12-18, `0.3.31`): `lake build` succeeds (142 jobs)
with no warning. No `sorry`, `admit`, `axiom` or `native_decide` occurs in
any module that the root imports. A scan of every constant of those modules
with `Lean.collectAxioms` (6853 constants, among them 3209 theorems and 2752
definitions, auxiliary ones included; counted by the module that defines them) finds only `propext`, `Classical.choice` and `Quot.sound`, no
`sorryAx`, and no declared axiom. `StreamLog/Open.lean` is not imported by the root; it holds no
statement at present (see "Open").

## Conventions of the development

- **Raw named syntax.** Variables and names are natural numbers, binders are
  named, and there is no quotient by α-equivalence, by renaming of the free
  variables of a task, or by variant equivalence `≐` of stacks. Wherever the
  specification says "α-rename" or "fresh", the Lean statement has a
  freshness premise. Substitution does not rename binders; it is
  capture-avoiding only for representatives whose binders are apart from the
  range of the substitution, and the lemmas state that
  (`Proc.BindersApart`).
- `Pi` stands for the linear context `Π`. `O` is a predicate on variables.
- A judgment `O;Γ;Δ;Π ⊢ P` is `Typed D O Γ Δ Pi P`; `O;Γ;Δ ⊢ₚ G` is
  `PTyped D Δ O Γ G`; `Δ ⊢ S` is `WT P Δ S`.

## Modules

| Module | Content |
| --- | --- |
| `Syntax`, `Typing`, `Subst`, `Basic` | §1, §2, the definitions of §4.2 (admissible substitution, `Γθ`, `Oθ`, realization, `ρ ; θ`); built-in symbols, signature schemas, name-free types and instances (§1.2, §1.8); type parameters, unrestricted or name-free (`TParam`), data types with parameters, instance substitutions (`Inst`, `InstSubst`), the instance of a call recorded at the call (`Ref`), `τσ`, `Gσ`, `Pσ`, `Γσ` (`Ty.isubst`, `Goal.tsubst`, `Proc.tsubst`, `Ctx.tsubst`), constants with integer literals at `rat` (`Decls.ConstTy`) (§1.2, §1.9); the goals of v0.12 (§1.4): a negated call `Goal.neg p ū G` and an aggregate `Goal.agg k d zs p ū G`, its tuple variables `zs` binders of the atom only (`Subst.eraseL`), and `Goal.Positive` for the goals of v0.11. No typing rule and no search rule has them yet, so every result about typed goals or derivations holds of them vacuously (register D4, step 1). **The constructs of v0.13** (§1, §2.5 of v0.13, since `0.3.30`) in the same syntax and typing: the types `snd τ`, `rcv τ` and `msg τ σs` (`Ty.msgOf`: the payload alone without promises); a send with capabilities `Action.sendc k t ws`, `Action.group w q es`, a receive binding promises `Proc.recvc k x ys P`, `Proc.on k x ys P Q`, and `Proc.newce c cp cm τ κ P` (`ν` binding a channel and its two ends, names of their own); the ends typed by `HasTy.sndEnd`, `rcvEnd`, the processes by `Typed.sendc`, `recvc`, `on`, `group`, `newce`. The promise binders `ys` count in `bv` and `vars`, `fcaps` holds the free capabilities only, and a capability substitution erases the binders (`CapSubst.eraseL`). Every static lemma below holds for them; the step relations of `Dynamic` are those of v0.12 (`Proc.V12` is the fragment), those of v0.13 are in `Dynamic13` |
| `Regression` | §4.5, the cases about the static layer: R1–R6, R9–R11, R14, R17, R18, R22 |
| `Regression13` | The static layer of v0.13, before the proofs that use it: a receive's promise variable is bound (not in `fcaps`, untouched by a capability substitution, which does reach a free one); the receive puts the promise into `Π` and its body must fulfil it (a body `0` is not typed); `ν` with ends types a send on the send end and not a receive on it |
| `Facts` | (F1)–(F7), (U1)–(U3) |
| `Weaken` | Lemma 4(ii), Lemma 2ₚ(o), Lemma 9 |
| `SubstLemma` | Lemma 1, Lemma 3, Lemma 4(i) |
| `Compose`, `Promise`, `Expand` | Lemma 2ₚ(p), Lemma 2(i)–(iii), Lemma 4(iv) |
| `Dynamic` | §3: states, statuses, labels, `SStep` (§3.4, with S-BUILTIN, and S-NOT and S-AGG of v0.12 with their three cases each, a divergent branch stepping to itself; they read the outcome of the traversal of the level below from the program, `Program.negates` and `Program.collects`, at the predicate with its instance erased and, for an aggregate, at the atom with its tuple variables numbered (`canonAtom`), and `agg(S)` from `Program.aggregate`), the reference traversal `DStep`/`Trav`, search moves, the search tree `Node`, branches with history `HChild`, the rules of §3.3–§3.6 (`LStep`, `Raises`, `TStep`, `Step`), identified configurations (`IStep`); `⟦b⟧`, `C_b` (`Program.Completes`), values (`Program.IsValue`) |
| `ConfigTyping` | §4.1: `WM`, `WellModed`, `WellModedH`, `Realized`, `StatusCoh`, `SearchInv`, `TaskTyped`, `WTW`/`WT`; closed types in a state and `Δ ⊢ S` of v0.10.1 (`Proc.TClosed`, `State.TClosed`, `TaskClosed`, `WTC`); the standing hypotheses `Program.Ok` and `MguTyped`; the conditions (B1)–(B4) on built-ins (`BuiltinOk`, `BuiltinsOk`) |
| `Builtin` | §1.8: `member` as an instance of the schema (`memberSchema`, `memberInterp`, `memberCompletions`, `member_instance`, `member_ok`) |
| `RegressionDyn` | §4.5, the cases about the dynamic layer: R7, R8, R12, R13, R15, R16, R19, R20, R21, R23, R24, R25; a fixture table of built-ins that satisfies (B1)–(B4) (`fixture_builtins_ok`) |
| `RegressionTP` | §4.5, the cases of type parameters and integer literals: R26, R27, R29, R30; a fixture with `list(α)`, `len` of §2.6 and a table with `ord::lt`, `set::to_list`, `int::add` that satisfies (B1)–(B4) (`fixtureT_builtins_ok`) |
| `RegressionV12` | the goals of v0.12 (§1.4): a substitution leaves the tuple variables of an aggregate alone (they are binders), substitutes its destination and its atom's other variables; neither new goal is `Goal.Positive`. R31 and R33 (§4.5): where the traversal of the level below is infinite, S-NOT and S-AGG step to themselves and to nothing else, so every stack the search reaches is the first one: it neither stops nor answers (R33: no `n = 1` from the answers so far). R32 is in `RegressionPerfect`; R34 comes with Theorem 5(f) of v0.12 |
| `DynBasic`, `Strengthen`, `PureAux` | auxiliary: fresh variables, restriction of a context to the variables of a process (strengthening), typed lists, composition of substitutions on terms and goals |
| `Unify` | §1.7, §4.2: first-order unification with occurs check; existence of mgus (`exists_mgu`) and (A3) for every mgu (`mguTyped`), which discharge `MguExists` and `MguTyped` |
| `Search`, `SearchProgress` | Lemma 5, Lemma 6(b) as far as it does not rest on 6(a) |
| `PresAux`, `Preservation` | Theorem 1 |
| `Realize` | Lemma 4(iii) |
| `Instantiate` | Lemma 10(a); R26 derived from it |
| `Closed` | Lemma 10(b); Theorem 1 for `Δ ⊢ S` of v0.10.1 (`theorem1_closed`); closed search goals |
| `Observe` | Lemma 10(d) for the pure search (since 0.2.44 S-NOT and S-AGG read their outcome at the call with its instance, so `VariantsUniform` asks that it be the same at every instance) |
| `Instances` | Lemma 10(c): the dependency graph of §1.9 as data (`DepGraph`: declarations, their type parameters, their uses with instances), groups as mutual reachability, the rule on recursive groups (`DepGraph.WF`); `Inst` as the least set closed under uses (`InInst`) is finite (`lemma10_c`), by induction on the number of reachable declarations, which falls when a use leaves its group (`reachCount_lt`); R28 (`r28Graph`, `r28_wf`, `r28_inst`, `r28_inst_all`, `r28_ints`) |
| `Witness` | Lemma 5(e2) at its final instances and Lemma 5(e3): paths with history head first with the unifiers of their S-UNIFY steps (`HPath`, `finSubst`); the final history begins with every earlier history under the later unifiers (`HPath.history`); at a success leaf every earlier entry has a value of its type as final instance (`lemma5_e2_final`, `lemma5_e2_intro`, `lemma5_e2_terms`); ground proof trees (`Holds`) and the soundness of a successful path (`lemma5_e3`, `lemma5_e3_answer`); `lemma5_e3_with`: the proof tree over a program with the declarations, variants and built-ins that decides negated calls and aggregates otherwise, where the path passes them exhausted (`lemma5_e3` is its case for the program itself) |
| `ObserveProc` | Lemma 10(d) for the rules of §3.3 to §3.6: erasure of processes, statuses, tasks and states (`Proc.erase`, `Status.erase`, `Task.erase`, `State.erase`); a variant `Bσ` has the erasure of `B` (`Proc.erase_tsubst`); every rule is matched on a state of the same erasure (`lstep_erase`, `raises_erase`, `tstep_erase`, `step_erase`), and so is every finite execution, with the same labels (`exec_erase`, `lemma10_d`) |
| `Rename` | Renamings (bijections of the variables and of the names, `Ren`) on terms, goals, processes and contexts; typing is invariant under them (`HasTy.ren`, `Query.ren`, `PTyped.ren`, `Typed.ren`); a variant of a well-typed clause is well-typed (`PureClauseOk.ren`, `ProcClauseOk.ren`); the standing hypotheses on the clauses as written (`Program.OkC`) imply `Program.Ok` (`Program.OkC.ok`) and `VariantsClosed`; Theorem 1 under them (`theorem1_clauses`, `theorem1_closed_clauses`) |
| `MguVariant` | Lemma 6, its lemma on mgus: a finite injective assignment extends to a renaming (`Ren.extend`); two mgus of one problem differ by a renaming that leaves the variables outside the problem alone (`IsMgu.variant`), so what they make of a tuple and of a goal are variants (`IsMgu.substL_variant`, `IsMgu.goal_variant`) |
| `Determinism` | Variant equivalence of branches and stacks (`Branch.Variant`, `Stack.Variant`, §3.4); Lemma 6(a) (`lemma6_a`, `SStep.det`) and the step-for-step part of 6(b) (`lemma6_b`, `DStep.det`) |
| `Tree` | The ordered search tree: paths in left-to-right order (`PathLeft`, a strict order under which neither path is a prefix of the other); two nodes at one path are variants (`Node.variant`) with as many children (`Node.child_lt`); every configuration of the traversal is a prefix of the tree (`Prefix`, `Trav.prefix`); Lemma 8 (I2), (I3) and the exhausted case; Lemma 6(c) for the traversal |
| `Levels` | Lemma 6(c) at the collection and action levels: at exhaustion an `all` has collected `{ tη \| η ∈ Y }` (`lemma6_c_collection`), and the set value that R-ALL-DONE and R-ALL-FAIL compare with the destination is one term for the query and the template (`lemma6_c_action`, with `SetOf.unique`, `canonical_unique`) |
| `Traverse` | Lemma 8, the second part: a node with a finite subtree is traversed in finitely many steps, yielding the answers of the success leaves below it in left-to-right order (`traverse_finite`); a node with an infinite subtree is never left (`traverse_infinite`); at the root, a finite tree is exhausted with all its answers and an infinite one never (`lemma8_finite_root`, `lemma8_infinite_root`) |
| `Variants` | Fresh variants exist (§1.7): a renaming apart from any finite set (`Ren.apart`, from transpositions `Ren.swap`); `VariantsExist` for the variants of §1.7 (`variantsExist_of_clauses`); Lemma 5(b) without hypotheses for them (`lemma5_b_progress_clauses`) |
| `RenameTask` | §3.1: the typing of a task is invariant under its renaming, its search status included (`TaskTyped.ren`, `WT.ren_task`, `theorem1_ren`); mgus and the reference traversal are equivariant (`IsMgu.ren`, `SStep.ren`, `DStep.ren`, `Trav.ren`); the variants of §1.7 as a relation (`clauseVariants`) satisfy the hypotheses this needs |
| `LeastModel` | §3.4 *Declarative semantics* and §3.6, from the clauses as written: derivations by ground clause instances, a call reading the clauses of the called predicate at the instance recorded at the call (`Derives`, with the witnesses of `∃` as a parameter), the least model `M_{Cls,Δ}` at an instance (`ModelAt`) and at some instance (`Model`), `Reach(p)` (`PReach`), the active domain (`Adom`), `lfp(T_p)` (`InExtAt`, `InExt`), the instances of `T_p` (`TBody`, `TClosed`), and GPU eligibility (`Eligible`) |
| `RegressionBulk` | §4.5, the cases about the least model: R25's model half (`FxB.R25.not_model`, and `p25` is not eligible), R12's model half (`FxB.R12.model`); `p21` of R21 is eligible with `p21(1)` in `lfp(T_p21)`, so `Eligible` is not vacuous |
| `Bulk` | Lemma 7 (`lemma7`, `lemma7_rows`, `lemma7_world`); `InExtAt` is the least set closed under `T_p` (`inExt_closed`, `inExt_least`); `bulkTyped` from `ext(p)` (`bulkTyped_of_ext`) |
| `Completeness` | Theorem 5(b), completeness by lifting: derivations with their size (`DerivesN`), the converses of the lemmas of Lemma 5(e3) (`DerivesN.congr`, `congr_fv`, `subst`, `thread`, `eqs`, `ren`), free variables of goals (`Goal.fv`), the lifting step (`liftWith`, for a ground proof over a program that decides negated calls and aggregates otherwise, where it passes them with an exhausted outcome; `lift`, the program itself), `theorem5_b`, `theorem5_b_model`, `theorem5_b_clauses` |
| `Theorem5Tree` | Theorem 5 on the ordered search tree: a step with history is a step of the tree (`HChild.child`, `Star.node`), a node of the tree is the end of a path with history (`Node.hpath`, since every variable of a well-moded branch occurs in its goal, `WM.vars_goal`, `PTyped.obl_vars`); `theorem5_a_tree`, `theorem5_a_answer`, `theorem5_b_tree`, `theorem5_c_finite`; Theorem 5(f), world independence (`theorem5_f`, `theorem5_f_model`, through `WM.weaken_names` and `WVal.weaken`) |
| `Leftmost` | Theorem 5(c) for an infinite tree: the leftmost infinite branch (`OnLeftmost`), a node of it at every depth by König's step (`OnLeftmost.extend`, `leftmost_exists`), all on one chain (`OnLeftmost.chain`, `OnLeftmost.unique`); the traversal reaches every node of it with exactly the leaves to its left yielded (`traverse_leftmost`) and never yields another (`yielded_left`); `theorem5_c_infinite` |
| `Perfect` | §1.6, §3.4 of v0.12: atoms and tuples read in an interpretation (`Program.AtomIn`, `Program.TupleIn`); the program that decides negated calls and aggregates in it (`Program.withModel`, `negatesIn`, `collectsIn`); stratification (`Goal.Strat`, `Stratified`); the perfect model built level by level (`Perf`, `PerfectModel`), a derivation at a level reading only the levels below (`Derives.level`, `Model.level`), each level stable once built (`Perf.stable`), the model a fixpoint read in itself (`PerfectModel.fixpoint`) and the least model for a program without the two goals (`PerfectModel.positive`); the hypothesis that the outcomes agree with a model (`Program.OutcomesAgree`), `agg(S)` a function of the set (`Program.AggSet`), divergent nodes (`Program.Divergent`, `Program.Divergent.self`); the search stays at the level of its query (`HChild.strat`, `Star.strat`); the hypothesis asked at the nodes of one tree (`Program.AgreeAt`) and below a level (`Program.OutcomesAgreeBelow`, `.at`, `of_below`); the tree of a built-in query has no negated call (`Goal.Basic`, `Program.AgreeAt.of_basic`). Interpretations are of atoms at an instance (`Interp := Ref → List Term → Prop`), as `ModelAt` reads them |
| `RegressionPerfect` | R32 (§4.5): stratified with `late` at level 0 and `nlate` at 1; `late(1)` in the perfect model, `late(2)` not (`R32.late_one`, `late_two_not`); so `nlate(1)` not and `nlate(2)` in it (`nlate_one_not`, `nlate_two`); with the true outcomes the branch at `¬late(1)` is divergent and its only child is itself (`divergent`, `only_itself`); those outcomes agree with the perfect model (`R32.agree`), so `Program.OutcomesAgree` is not vacuous |
| `Theorem5Perfect` | Theorem 5(a) and (b) of v0.12 for the perfect model under the agreement of the outcomes at the nodes of the tree (`theorem5_a_perfect_at`, `theorem5_b_perfect_at`) or everywhere (`theorem5_a_perfect`, `theorem5_a_perfect_model`, `theorem5_b_perfect`, `theorem5_b_perfect_model`); a divergent node makes the tree infinite (`Program.Divergent.not_finite`), so for a finite tree completeness is unconditional (`theorem5_b_perfect_finite`) |
| `Theorem5Levels` | the outcomes of the sub-searches agree with the perfect model (`outcomesAgree_perfect`), by induction on the levels (`outcomesAgree_below`), if they are those of the reference traversals (`Program.SubSearchOk`): a sub-search is a realized query (`negRoot`, `aggRoot`: an aggregate's tuple variables all occur in its atom), the answers of its success leaves are in the model (`atomIn_of_leaf`) and every atom of the model is such an answer when the traversal ends (`leaf_of_atomIn`), for negated calls (`neg_agree`) and aggregates (`agg_agree`, with `aggInst_canon` relating the numbered atom to the tuple); hence **Theorem 5(a) and (b) of v0.12** (`theorem5_a_v12`, `theorem5_b_v12`) |
| `World12` | Theorem 5(f) and Lemma 7(b) of v0.12, directly ("names come from the inputs", §4.3): values of a world (`VW`); a term of a clause has a value of `Δ` when its variables have (`HasTy.vw_subst`), and by inversion its variables have when it has (`HasTy.vw_inv`, with `Decls.ConInst.functional`); the inputs and outputs of a query and the parameters of a clause head (`QArgs.inp_tyL`, `QArgs.out_inv`, `QArgs.all_vw`, `qargs_head`, `qOuts_head`, `head_param`, `head_pos`); built-in atoms with inputs in `Δ` have all columns in `Δ` (`builtin_allVW`, B2 and B4); **the mode argument** (`derives_world`): a derivation whose ground variables have values of `Δ` is one with the witnesses of `Δ` and with negated calls and aggregates read in a model that agrees on atoms with inputs in `Δ`, and every obligation gets a value of `Δ`; for one atom (`atom_world`) and by levels (`world_levels`); hence `theorem5_f_v12` and `lemma7_v12` |
| `Consumers` | Theorem 5(d) and (e) at the level of tasks: a search step of a task (`SearchStep`) is a step of the traversal; for `all` the search configurations are those of the traversal with the answers projected (`theorem5_d_all`, `theorem5_d_all_exhausted`, `theorem5_d_all_set`), for `once` and `if` those before the first yield (`theorem5_d_first`, `theorem5_d_no`); a search reads neither `Φ`, `M` nor the other tasks (`theorem5_e_local`, `theorem5_e_raises`), another task never changes it (`TStep.other_unchanged`), and its steps are the same in every state (`theorem5_e`) |
| `Theorem4b` | Theorem 4(b) at the level of results (`theorem4_b_answers`, `theorem4_b_collection`); the model of an eligible predicate is the same at every instance (`ModelAt.inst_inv`, through `Goal.eraseI` and `Derives.eraseI`, on the positive clauses that eligibility asks for); substitutions that agree on the query (`subst_eq_of_agree`) |
| `RegressionProgress` | Before Theorem 2: two tasks whose pending `ν`-binders share a name have no step in the mechanization (R-NEWC takes the binder's own name), which is why Theorem 2 assumes `State.BindersApart` |
| `Theorem2` | Theorem 2 (`theorem2`, from `progress_run` and `progress_srch`) and its consequence for R-HALT-δ (`theorem2_dead`); the hypotheses `State.BindersApart`, `ProcVariantsExist`, `SetValuesExist`, `BulkSetsExist`, `ExtInhabited`, and since `0.3.30` `State.V12` (the tasks are processes of v0.12: the typing covers v0.13, the steps here do not) |
| `Theorem3c` | Theorem 3(c) (`theorem3_c`): executions with actors (`AExec`), maximality and clause (ii) of fairness on them; resolution of a future is stable in a well-typed state (`TStep.store_stable`) |
| `Corollary11` | Corollary 1.1 (`corollary1_1`): tracked calls and the represented process `B ▹ P[x̄ ↦ r̄]` (`rep`), the steps of a body with their substitution (`BStep`) and their soundness (`bstep_sound`), tracked executions (`OwnStep`, `TExec`), the invariant of the sketch (`CInv`, `TGood`) and its preservation; `▹` under a substitution that reaches the continuation (`Proc.thread_subst_gen`), its associativity, `expand` before a continuation (`expand_thread`) |
| `Dynamic13` | §3.1–§3.3 of v0.13 (since `0.3.31`): free names `Proc.fn`; states `State13` with messages `⟨v ; φ̄!⟩` (`Msg`), mailboxes with a failure mark and the names of their ends (`MBox`), groups `𝔾` and `grp`; labels with `caught(e)` (`Label13`); `reach(S)` (`Reach`), closed, abandoned and plainly abandoned channels, membership of groups (`Anc`, `HasMember`) and doomed tasks; settling (`settle`); the rules: `LStep13` (one task; a send and a receive of v0.12 are read as ones without capabilities, `Proc.sendView`, `recvView`), `Raises13`, `Rule13` (with R-GROUP, R-ERROR with `err` or `caught` and the marks on channels and groups, R-WAKE of a doomed task, R-KILL), `TStep13` (a rule followed by settling), `Step13` with R-HALT. The errors `closed`, `dropped`, `aborted` join `Err` |
| `RegressionDyn13` | §4.5, the cases of v0.13's dynamics before the proofs: R35 (`reach` follows a message only from a reachable receive end; an end in an unreadable queue keeps nothing open; settling empties the queue), R36's dynamic half (dropping the last receive end abandons the channel, settling empties the queue and poisons `φ` with `dropped`), R37 (a receiver at a closed channel is woken and raises `closed`; one that holds `c` is deadlocked as in v0.12), R38 (the remaining member of a failed group has only R-WAKE and R-KILL, and the group's future is resolved by the settling of the R-KILL step, not before), R39 (abandoned but not plainly: both R-SEND and R-SEND-GONE; plainly abandoned: only R-SEND-GONE); and the counterexample of erratum E7 (`E7`) |
| `Names13` | Where names come from: a value or capability substitution brings only the names of its range (`Proc.fn_subst`, `Proc.fn_csubst`), `B ▹ Q` the names of both (`Proc.fn_thread`), an expansion those and the actuals' (`fn_expand`), a receive those of the message (`fn_recvCont`); an mgu no name its problem lacks (`IsMgu.names`) |
| `Lemma11` | Lemma 11 (`lemma11`, and `lemma11_rule` before settling) by a frame argument (`old_of_frame`: tasks, stored values and queues of the new state have old names) per rule (`lstep_fn`, `lstep_Φ`, `lstep_M`), and settling adds no name (`reach_of_settle`); the corollaries `lemma11_closed`, `lemma11_abandoned`, `lemma11_closed_empty` |
| `Lifting` | Corollary 1.1 for every execution, the lifting (L1)–(L3): a step of the represented process is a step of the body (`lstep_body`, the converse of `bstep_sound`, for a body that returns, `Proc.Returns`) and so of the call (`tstep_own`); executions without the freshness convention (`UOwnStep`, `UExec`); the tuple moved apart outside the body and the continuation (`Subst.apart`, `Ctx.apart`), which keeps the invariant (`TGood.reapart`; the obligations lie in the process, `Typed.obl_vars`); tracked executions with that re-representation (`RExec`, `RExec.good`); `UExec.lift`; `corollary1_1_every` |
| `Theorem3` | Theorem 3(a)(b) for well-typed states (`theorem3_a`, `theorem3_b`, `theorem3_no_second_bind`) and in every state reachable from one (`theorem3_a_reach`, `theorem3_b_reach`) |
| `Theorem4` | Theorem 4(a) at the level of the task (`theorem4_a_step`, `theorem4_a_raises`, from `LStep.bulk_inv`, `Raises.bulk_inv`) and over states (`Swap`, `theorem4_a_tstep`, `theorem4_a_halt`, `theorem4_a_bisim`) |
| `Theorem4Bisim` | Theorem 4(b) as a weak bisimulation and 4(c), for any program whose exhausted search of the query collects exactly the bulk answers (`CollectsBulk`, Theorem 4(b) at the level of results; for v0.11 `collectsBulk_v11`): the relation `𝓡` of the sketch (`AllBulk`), steps of other tasks carried across (`TStep.transport`), search steps as `τ` steps of the state (`search_lift`), the traversal of a finite tree finishing from every configuration (`trav_finish`); `theorem4_b_forth`, `theorem4_b_back`; executions with their visible labels (`WExec`, `WTrace`), `theorem4_b_traces`; the outcome labels (`trav_next`, `all_moves`, `bulk_moves`, `theorem4_b_halt_forth`, `theorem4_b_halt_back`, `WCompleted`, `theorem4_b_completed`); `theorem4_c_step`, `theorem4_c_live`, `theorem4_c_no_halt`, `theorem4_c` |
| `Theorem4v12` | Theorem 4(b) of v0.12: rows typed in the empty world (`TyL.allVW`, `AllVW.tyL`, `TyL.ground_row`), inputs without names kept by an answer (`InpVW.subst`), an exhausted traversal leaves a finite tree (`finiteAt_of_exhausted`); `theorem4_b_answers_v12`, `theorem4_b_collection_v12`; `collectsBulk_v12`, and with it `theorem4_b_traces_v12`, `theorem4_b_completed_v12` |
| `Outcomes` | the outcomes of the sub-searches exist, level by level: the outcome of a traversal (`negOfTrav`, `collOfTrav`); the search of a query of level `L` reads outcomes only below `L` (`SStep.strat`, `SStep.outcomes`, `Trav.outcomes`), that of a built-in none (`SStep.basic`, `Trav.basic`); the programs of the levels (`Program.outLev`) and the program with the outcomes of the sub-searches (`Program.leveled`), whose outcomes are those of its traversals (`Program.leveled_negates`, `Program.leveled_collects`); the canonical atom of an aggregate is the atom renamed (`canon_ren` by `Ren.extend`, `canonAtom_eq_ren`), and the tuples of a typed aggregate are ground and typed (`QArgs.vw_vars`, `agg_tuples`, `collOfTrav_canon`, `collOfTrav_canon_infinite`, `aggTyped_of_trav`); every level satisfies the standing hypotheses (`Program.outLev_okC`, `Program.leveled_okC`); `Program.leveled_subSearchOk`; the perfect model ignores the outcomes (`PerfectModel.withOutcomes`); `theorem5_a_leveled`, `theorem5_b_leveled` |
| `Theorem5` | Theorem 5(a), soundness (`theorem5_a`, `theorem5_a_model`): proof trees over variants are derivations over the clauses as written (`Holds.derives`, through `Derives.pull` for the renaming of variables, `PTyped.names_nil` for names, `Goal.ArityOk` for arities) |
| `Open` | formulated, not proved (not imported by the root); no statement at present |

## Map of §4

Status: **P** proved; **P\*** proved under a hypothesis named in the next
section; **part** partly; **—** not formulated.

### §4.2, facts

| Spec | Lean | File | Status |
| --- | --- | --- | --- |
| (F1) | `F1` | `Facts` | P |
| (F2) | `F2` | `Facts` | P |
| (F3) | `F3`, `F3_vars`, `F3_term`, `F3_pair` | `Facts` | P |
| (F4) | `F4`, `F4_eq`, `F4_dom` | `Facts` | P |
| (F5) | `F5`, `F5'` | `Facts` | P |
| (F6) | `F6`, `F6_union` | `Facts` | P |
| (F7) | `F7`, `F7_mixed` | `Facts` | P |
| (U1) | `U1`, `U1_of_closed`, `U1_allU` | `Facts` | P |
| (U2) | `U2` | `Facts` | P |
| (U3) | `U3`, `U3_vars` | `Facts` | P |
| Existence of `mgu(t₁, t₂)` (convention before Lemma 1, §1.7): unifiable terms have an mgu in the sense of `IsMgu` | `exists_mgu`; `mguExists` (`SearchProgress`) | `Unify` | P |
| (A3) for `mgu(t₁, t₂)` (§4.2, after (A3)): every mgu of two lists typed at the same types is type-preserving | `mguTyped`; `TyPres.of_mgu`, `IsMgu.admissible'` | `Unify` | P |

### §4.2, lemmas

Since `0.3.30` the process judgment has the rules of v0.13 (send with capabilities,
receive with promises, `on`, `group`, `ν` with ends), and every lemma of this table holds
for them: each induction over the typing has their cases. Lemma 2(i) is proved in the form
`Typed.csubst_gen'`, where the substitution varies under the binders of promises.

| Spec | Lean | File | Status |
| --- | --- | --- | --- |
| Lemma 1, value form | `lemma1_value` | `SubstLemma` | P |
| Lemma 1, admissible `θ` | `lemma1`, `lemma1_pure`, `lemma1_wf` | `SubstLemma` | P |
| Lemma 2(i) | `lemma2_i`, `lemma2_i_wf` | `Promise` | P |
| Lemma 2(ii) | `lemma2_ii`, `lemma2_ii_strong` (`Compose`), `lemma2_ii_reach` (`Expand`) | | P |
| Lemma 2(iii) | `lemma2_iii` | `Compose` | P |
| Lemma 2ₚ(o) | `lemma2p_o` | `Weaken` | P |
| Lemma 2ₚ(p) | `lemma2p_p`, `lemma2p_p_strong` | `Compose` | P |
| Lemma 3 | `lemma3`, `lemma3_wf` | `SubstLemma` | P |
| Lemma 4(i) | `lemma4_i`, `lemma4_i_wf`, `lemma4_i_head`, `lemma4_i_pure` | `SubstLemma` | P |
| Lemma 4(ii) | `lemma4_ii`, `lemma4_ii_names`, `Realizes.weaken_names` | `Weaken` | P |
| Lemma 4(iii-a) | `lemma4_iiia`, `Proc.ex_rename` | `Realize` | P |
| Lemma 4(iii-b), value for a binder | `lemma4_iiib_value`, `Realizes.upd_value` | `Realize` | P |
| Lemma 4(iii-b), unifier | `Realizes.seq`, `Realizes.seq_mark`, `Realizes.subst_seq`, `lemma4_iiib_unifier`; instances `lemma4_iiib_unify'` (R-UNIFY), `lemma4_iiib_dest'` (R-ALL-DONE, R-TAB-ALL, R-GPU-ALL), `lemma4_iiib_answer'`, `lemma4_iiib_once'` (R-ONCE-YES, R-IF-YES); the unprimed instances take `MguTyped` (proved) as a premise | `Realize` | P; P\* (`Program.Ok`) for `lemma4_iiib_once'` |
| Lemma 4(iii-b), new variable | `lemma4_iiib_newvar`, `Realizes.upd_var` | `Realize` | P |
| Lemma 4(iii), (iii-a) then (iii-b) for R-EXISTS | `lemma4_iii_exists` | `Realize` | P |
| Lemma 4(iv) | `lemma4_iv` | `Expand` | P |
| Lemma 5(a) | `lemma5_a`, `lemma5_a_sig` (`PresAux`) | `Search` | P |
| Lemma 5(b), the step keeps branches well-moded | `lemma5_b'`, `lemma5_b_stack'` (unprimed: with the premise `MguTyped`); the case of a built-in, one case for every built-in: `WM.builtin` | `Search` | P\* (`Program.Ok`) |
| Lemma 5(b), an S-rule applies; S-BUILTIN is never stuck; a call is a realized query | `lemma5_b_progress'` (unprimed: with the premise `MguExists`), `IsMgu.unifiable`, `WM.builtin_values`, `WM.call_realized`; for the variants of §1.7, without hypotheses: `lemma5_b_progress_clauses` (`variantsExist_of_clauses`, `Ren.apart`) | `SearchProgress`, `Search`, `Variants` | P\* (`VariantsExist`); P for the variants of §1.7 |
| Lemma 5(c) | `lemma5_c'` (unprimed: with `MguTyped`) | `Search` | P\* (`Program.Ok`) |
| Lemma 5(d) | `lemma5_d'` (unprimed: with `MguTyped`), `lemma5_d_answer`, `lemma5_d_subst` | `Search` | P\* (`Program.Ok`) |
| Lemma 5(e1) | `lemma5_e1'`, `lemma5_e1_step'` (unprimed: with `MguTyped`), `lemma5_e1_root` | `Search` | P\* (`Program.Ok`) |
| Lemma 5(e2), `O = ∅` and the history is variable-free and typed | `lemma5_e2` | `Search` | P |
| Lemma 5(e2), final instances `↓` | `lemma5_e2_final`: on a path to a success leaf, every entry of the history of an earlier step has as final instance (under the unifiers of the later S-UNIFY steps, `finSubst`) a variable-free term of its declared type; `lemma5_e2_intro`: the variable chosen at an S-EXISTS step has as final instance the entry of the final history at the position of that step, a value of the binder's type; `lemma5_e2_terms`: a term whose variables occur in the tuple or the history of a step has a variable-free final instance. Positions are list positions, so a name introduced twice (R13) has two entries | `Witness` | P |
| Lemma 5(e3) | `lemma5_e3`: on a path to a success leaf, the goal of every step holds under the later unifiers (`Holds`): its equations hold syntactically, each `∃` has as witness the final instance of the variable its S-EXISTS step chose, its built-in atoms are in their interpretation, and each call of a declared predicate is the head of an instance of the clause variant its S-CALL step selected, whose body holds in turn, each parameter replaced by the actual under the later unifiers. `lemma5_e3_answer`: at the query, the answer `r` is variable-free, the final instance of `ū`, and `p(r)` has such a tree. Takes the interpretations of built-ins to be sets of values (`Program.InterpGround`, §1.8) | `Witness` | P (`InterpGround`) |
| Lemma 6(a) | `lemma6_a`: if `Ξ₁ ≐ Ξ₂` and both step, the successors are variants, and one head is an answer iff the other is; `SStep.det`: all successors of one stack are variants, whatever mgu and fresh variables are chosen. `≐` is `Stack.Variant` (branch-wise, each pair by its own renaming, §3.4). Mgus are unique up to a renaming that leaves the variables outside the problem alone (`IsMgu.variant`, from `Ren.extend`) | `Determinism`, `MguVariant` | P\* (S-CALL takes the variants of §1.7, `clauseVariants`; (B1)–(B4) and `InterpGround`; the head of the second stack has the binders of its goal apart from an equation at its head, `Branch.UnifyApart`, which every well-moded branch has, `WellModed.unifyApart`) |
| Lemma 6(b) | `lemma6_b`: two traversals of a realized query of the same length have variant stacks and the same answer substitutions, step for step (`DStep.det` for one step); `lemma6_b_answer` (the answer substitution at a ground `r` is unique as a substitution), `lemma6_b_ground` (`≐` is the identity on ground first components) | `Determinism`, `Search` | P\* (`Program.Ok`, `clauseVariants`, `InterpGround`, the root well-moded) |
| Lemma 6(c), the traversal | `lemma6_c`: two traversals that exhaust the tree end with the same `Y`; two configurations with one answer yielded have yielded the same one; exhaustion without an answer excludes any answer. The tree's shape: nodes at one path are variants (`Node.variant`), a success leaf has one answer substitution (`AnswerAt.unique`) | `Tree` | P\* (`TreeOk`: `Program.Ok`, `clauseVariants`, `InterpGround`, the root well-moded) |
| Lemma 6(c), collection | `lemma6_c_collection`: a task in status `srch([], A)` under `d = all(t : p(ū))` in a well-typed state (`SearchInv`) has collected `{ tη \| η ∈ Y }`, `Y` the answer sequence of the exhausted traversal; `lemma6_c_collection₂`: two such tasks with the same query and template have collected the same set | `Levels` | P\* (`TreeOk`) |
| Lemma 6(c), action | `lemma6_c_action`: the set value that R-ALL-DONE and R-ALL-FAIL compare with `d` is the set value of `{ tη \| η ∈ Y }`, one term for the query and the template; `lemma6_c_action₂`: two such tasks with the same destination meet the same set value, so both continue or both raise `fail`. For `once` and `if` the levels are the traversal's: the first answer is unique (`lemma6_c`), mgus are unique up to renaming (`IsMgu.variant`) | `Levels` | P\* (`TreeOk`; `≺` a strict total order on the collected values, `Program.StrictTotalOn`, which §1.2 gives on the name-free values of a type and the development does not assume of `Program.lt`) |
| Lemma 7 | `lemma7`: for a predicate `q` reachable from a GPU-eligible `p`, `q(v̄)` is in `M_{Cls,Δ}` iff it is in `lfp(T_p)` (`Model` ↔ `InExt`); `lemma7_rows`: its arguments are constants of the active domain, each of the type of its column, though the universes may contain names; `lemma7_world`: membership does not depend on `Δ`. `InExt` is `lfp(T_p)`: closed under `T_p` (`inExt_closed`) and contained in every set closed under it (`inExt_least`), so by Knaster–Tarski the least fixpoint. The proof follows the mode derivation of each clause (`derives_adom`), as the sketch does, with the types carried along. Both sides are defined from the clauses as written (`LeastModel`), each call reading the called clauses at its instance, typed there by Lemma 10(a) (`PureClauseOk.inst`) | `Bulk` | P\* (`Program.ClausesOk`, `DataWF`; `Eligible`, as §3.6 states it) |
| Lemma 8, (I1) without "is a node of `𝒯`" | `Trav.inv'`, `lemma5_trav'` (unprimed: with `MguTyped`) | `Search` | P\* (`Program.Ok`) |
| Lemma 8, (I2) | `lemma8_I2`: the entries of every configuration are nodes of `𝒯`, at paths pairwise in left-to-right order (`PathLeft.not_prefix`: distinct, none an ancestor of another) | `Tree` | P\* (`TreeOk`) |
| Lemma 8, (I3) | `lemma8_I3`: the nodes to the left of the stack are finitely many and closed under descendants; `Y` lists the answer substitutions of the success leaves to the left, in left-to-right order, one per leaf; every other success leaf is an entry or a descendant of one. `lemma8_exhausted`: with the stack empty, the whole tree is finite and `Y` lists every success leaf. "Completely visited" is read as this; that each node to the left once stood on a stack is not stated | `Tree` | P\* (`TreeOk`) |
| Lemma 8, second part, finite subtree | `traverse_finite`: a node whose subtree is finite (`FiniteAt`: one list holds every node below it) is traversed in finitely many steps, `(N :: Ξ, Y) ↦* (Ξ, Y · η_{l₁} ⋯ η_{lₘ})`, the success leaves `l₁, …, lₘ` below it in left-to-right order with their answer substitutions (`Leaves`); by induction on the length of that list, the children in turn (`traverse_list`). At the root: `lemma8_finite_root` | `Traverse` | P\* (`TreeOk`; S-CALL takes the variants of §1.7, which exist: `variantsExist_of_clauses`) |
| Lemma 8, second part, infinite subtree | `traverse_infinite`: from `(N :: Ξ, Y)` with an infinite subtree at `N`, no reachable configuration has `Ξ` or a proper suffix of it as its stack; every stack is `M ++ Ξ` with an entry of `M` whose subtree is infinite (an answer's subtree is finite, `finiteAt_answer`; a node with finitely many children whose subtrees are finite has a finite one, `finiteAt_of_kids`). At the root: `lemma8_infinite_root`, an infinite tree is never exhausted; with `lemma8_exhausted`, the traversal is exhausted exactly when the tree is finite | `Traverse` | P\* (`TreeOk`) |
| Lemma 9 | `lemma9_ch`, `lemma9_fut`, `lemma9_set` | `Weaken` | P |
| Lemma 10(a), "if `τ` is name-free, so is `τσ`" | `Ty.NameFree.isubst` | `Instantiate` | P\* (`DataWF`) |
| Lemma 10(a), terms, queries, pure goals, processes: `Γσ;Δσ ⊢ t : τσ`, `Γσ;Δσ ⊢q p(ū) ⇒ Γ₁σ`, `O;Γσ;Δσ ⊢ₚ Gσ`, `O;Γσ;Δσ;Πσ ⊢ Pσ`; modes and obligations unchanged | `HasTy.inst`, `Query.inst`, `PTyped.inst`, `Typed.inst`; a composite of instance substitutions is one, `InstSubst.comp` | `Instantiate` | P\* (`DataWF`) |
| Lemma 10(a), a clause well-typed with its parameters is well-typed at every instance | `PureClauseOk.inst`; `ProcClauseOk.inst` (also `ExtClosed`) | `Instantiate` | P\* (`DataWF`, `ExtClosed`) |
| Lemma 10(b), a call typed under a context of closed types is typed at a closed instance | `Query.close`; for all calls of a process at once `Typed.close` (`Pκ`, `κ` = `int` for every parameter) | `Closed` | P\* (`DataWF`) |
| Lemma 10(b), the variant at a closed instance has closed types | `Proc.tsubst_TClosed` (variants `Bσ`); for the program's variants the hypothesis `VariantsClosed` | `Closed` | P |
| Lemma 10(b) (v0.10.1), closedness in the sense of §4.1 holds in the initial state and is preserved by every step; it is a condition of `Δ ⊢ S` (`WTC`), not a consequence (R30) | `initial_wtc`, `theorem1_closed`, `theorem1_closed_star`; from `WT.close`, `WTW.closeC`, `WT.toC`, `step_TClosed`; also `lemma10b` (from `WT` with closed `Δ` and `State.TClosed`) | `Closed` | P\* (`Program.Ok`, `DataWF`, `ExtClosed`, `VariantsClosed`) |
| Lemma 10(b) (v0.10.1), the goals of a search status are closed (§4.1, "no separate condition on `Ξ` is needed") | `WTC.search_closed`, `trav_GClosed`, `sstep_GClosed`; `Goal.tsubst_TClosed`; the fixture satisfies the hypothesis, `FxT.pt_variantsClosed` | `Closed` | P\* (`PredVariantsClosed`); the contexts of search branches not covered |
| Lemma 10(c) | `DepGraph.lemma10_c`: for a dependency graph satisfying §1.9 (`DepGraph.WF`: uses are of declarations, the instance of a use is in types over the parameters of the using declaration, and a use inside a group has parameters of the using declaration as type arguments), the least set of pairs that contains finitely many given pairs and is closed under uses is finite: one list holds every pair, each instance by its values on the parameters of its declaration. Proof as sketched: the number of declarations reachable from a declaration (`reachCount`) does not grow along a use and falls when the use leaves the group, which orders the groups without computing them; inside a group the values stay among those of the instance entered with (`from_group`); induction on that number (`from_finite`) | `Instances` | P (for the graph as data, see "Type parameters" below) |
| Lemma 10(d), two variants at different instances differ only in written types | `Goal.erase_tsubst` | `Observe` | P |
| Lemma 10(d), search steps and the reference traversal do not observe types | `sstep_erase`, `dstep_erase`, `trav_erase` (same answer substitutions at every instance of the query); the fixture satisfies the hypothesis, `FxT.pt_uniform` | `Observe` | P\* (`VariantsUniform`); part: not for the rules of §3.3–§3.6 |
| Lemma 10(d), the rules of §3.3–§3.6 and executions | `lstep_erase`: a transition of a task is matched by every task with the same erasure, with the same label, the same effect on `Φ` and `M`, and a result with the same erasure, one case for each of the 25 rules of `LStep`; `raises_erase`, `tstep_erase` (R-END, R-PAR, R-SPAWN, R-ERROR and the task rules, with the `ν`-binders of the other tasks unchanged by erasure), `step_erase` (with R-HALT-✓ and R-HALT-δ); `exec_erase`: every finite execution (`Exec`) is matched with the same labels; `lemma10_d`: the initial process at two instances has the same executions up to erasure, so the same traces | `ObserveProc` | P\* (`VariantsUniform`, `ProcVariantsUniform`: the variants of a predicate or procedure at two instances differ only in written types and instances, as variants `Gσ`, `Bσ` do) |
| Lemma 11 (v0.13): every name of `reach(S')` is in `reach(S)`, was not allocated in `S` (the step allocated it), or is a name of `Ext`; hence closed and abandoned channels stay so, and a closed channel's empty queue stays empty | `lemma11`, `lemma11_rule`; `lemma11_closed`, `lemma11_abandoned`, `lemma11_closed_empty` | `Lemma11` | P\* (`State13.NamesOk`: `Ext` names are no futures, channels or ends, and the names of a search status are names of the task's process or of `Ext`, both parts of `Δ ⊢ S`, to be derived from the configuration typing of v0.13; `Program.NamesOk`: procedure bodies and the rows of `ext(p)` have no names but those of `Ext`). The case of `Ext` is not in the specification's statement: erratum E7 (`spec/ERRATA.md`; counterexample checked in `RegressionDyn13`) |
| Lemma 10(d), built-ins | by construction: `Program.completions` and `Program.interp` take no instance; checked in R29 | `Dynamic`, `RegressionTP` | P (by construction) |

### §4.1 and §4.3

| Spec | Lean | File | Status |
| --- | --- | --- | --- |
| `Δ₀ ⊢ ⟨∅, ∅, {⟨P₀, run⟩}⟩` | `initial_wt` | `Preservation` | P |
| Theorem 1 | `theorem1'`; per rule `lstep_preserves'`, `tstep_preserves'`; `theorem1_identified'`, `theorem1_star'` (unprimed: with the premise `MguTyped`). `WT` does not ask for closed types | `Preservation` | P\* (`Program.Ok`) |
| Theorem 1 for `Δ ⊢ S` of v0.10.1 (§4.1 with E1: closed types in the world, in the contexts of the tasks and in the types written in their processes) | `theorem1_closed`, `theorem1_closed_star`; initial state `initial_wtc` | `Closed` | P\* (`Program.Ok`, `DataWF`, `ExtClosed`, `VariantsClosed`) |
| Theorem 1 on the clauses as written: a variant of a well-typed clause is well-typed (§1.7, §2.1) | `theorem1_clauses`, `theorem1_closed_clauses`; `Program.OkC.ok` (`Program.OkC` gives `Program.Ok`), `PureClauseOk.ren`, `ProcClauseOk.ren`, `Typed.ren`; `VariantsClosed` from `Program.VariantsOf.closed` | `Rename` | P\* (`Program.OkC`: the clauses as written are well-typed, the variants the rules take are variants of them, `DataWF`, `ExtClosed`, (B1)–(B4)) |
| Theorem 1 for tasks identified up to renaming (§3.1): a renamed task, its search status included, is typed when the task is | `theorem1_ren`; `WT.ren_task`, `TaskTyped.ren`; `Trav.ren`, `SStep.ren`, `IsMgu.ren` | `RenameTask` | P\* (`Program.Ok`, `VariantsRen`, `InterpGround`; both hold for the variants of §1.7, `clauseVariants_ren`, and for interpretations that are sets of values) |
| `bulkTyped` of `Program.OkC` (the rows of `ext(p)` are typed tuples of constants), from `ext(p)` as defined | `bulkTyped_of_ext`: where every row of `bulkExt` is a row of `lfp(T_p)` of an eligible `p` | `Bulk` | P\* (`Program.ClausesOk`, `DataWF`) |
| Theorem 5(a) | `theorem5_a`: at the success leaf of every path of the search tree of a well-moded query `p(ū)`, whether depth-first search reaches it or not, the answer `r` is ground, is `ū` under the unifiers of the path, and `p(r)` is derived by ground instances of the clauses as written (`Derives`), so it is in `⟦p⟧` for a built-in and in the model at the instance of the query for a declared `p` (`theorem5_a_model`: `ModelAt`, `Model`). Since `r` is ground, `p(r)` is the only ground instance of `p(ū)η`. From Lemma 5(e3) (`Holds.derives`) | `Theorem5` | P\* (`Program.OkC`, `InterpGround`) |
| Theorem 5(b) | `theorem5_b`: for a well-moded query `p(ū)` and a substitution `γ` under which `p(ū)` has a ground proof (for a declared `p`: `p(ū)γ` is in the model at the instance of the query, `theorem5_b_model`), the search tree has a path to a success leaf whose answer is `ūγ`, so an answer substitution that is `γ` on `vars(ū)`. The lifting step (`lift`) is the sketch's: strong induction on the size of the ground proof (`DerivesN`), S-UNIFY by the mgu through which the proof factors (`IsMgu.mg`), S-EXISTS by a fresh variable taking the witness, S-CALL by the variant of the clause the proof used, its proof renamed into the variant and threaded before the rest, S-BUILTIN by the completion the proof gives and its equations. No traversal order enters; whether depth-first search reaches the leaf is (c) | `Completeness` | P\* (`Program.OkC`, `InterpGround`; S-CALL takes the variants of §1.7, `clauseVariants`, and variants apart from any finite set exist, `VariantsExist`; with `predVariants` exactly `clauseVariants` the two become one hypothesis, `theorem5_b_clauses`) |
| Theorem 5(a), (b) on the search tree `𝒯(p(ū))` | `theorem5_a_tree`: every success leaf of the tree has a ground answer `r` with `p(r)` derived; `theorem5_a_answer`: for an answer substitution `η` of a leaf (`AnswerAt`), `p(ū)η` is derived; `theorem5_b_tree`: for every `γ` under which the query has a ground proof, a success leaf has an answer substitution `η` with `ūη = ūγ`. The paths of the tree (`Node`) and the paths with history of Lemma 5(e) (`HChild`) are the same paths (`Star.node`, `Node.hpath`) | `Theorem5Tree` | P\* (`Program.OkC`, `InterpGround`; for (b) S-CALL takes exactly the variants of §1.7) |
| Theorem 5(a), (b) of v0.12, for the perfect model | `theorem5_a_perfect`, `theorem5_a_perfect_model`: the answer of every success leaf is in the perfect model `M_{Cls,Δ}` of §3.4 (`PerfectModel`): a path passes a negated call only by the exhausted case of S-NOT and an aggregate only by the exhausted case of S-AGG, and where the outcomes agree with the model these hold in it too (`lemma5_e3_with` for `Program.withModel`). `theorem5_b_perfect`, `theorem5_b_perfect_model`: if `p(ū)γ` has a ground proof in the perfect model, the tree has a success leaf with answer `ūγ` **or a divergent node** (`Program.Divergent`): without one, every negated call and aggregate the lifting meets has an exhausted outcome (an answer would put the negated atom in the model), and `liftWith` goes through. `theorem5_b_perfect_finite`: a finite tree has no divergent node (`Program.Divergent.not_finite`: a divergent node is its own child), so there completeness is unconditional, as §4.3 says | `Theorem5Perfect` | P\* (`Program.OkC`, `InterpGround`, `Program.OutcomesAgree` for the model, `Program.AggSet`; for (b) S-CALL takes exactly the variants of §1.7) |
| Theorem 5(a), (b) of v0.12, from the traversals | `theorem5_a_v12`: every answer of a well-moded query is in the perfect model at the instance of the query; `theorem5_b_v12`: an atom of the perfect model is the answer of a success leaf, or the tree has a divergent node. The hypothesis of the row above is proved (`outcomesAgree_perfect`) by induction on the levels, as §4.3 argues ("it uses (a) and (b) for the levels below"): the tree of a sub-search of level `L` negates and aggregates below `L` only, its success leaves give atoms of the model by (a), and an atom of the model gives a success leaf by (b) for its finite tree; built-ins have no negated call in their trees | `Theorem5Levels` | P\* (`Program.OkC`, `InterpGround`, S-CALL takes exactly the variants of §1.7, `Program.AggSet`, `Stratified`, and `Program.SubSearchOk`: the outcomes the program supplies are those of the traversals) |
| Theorem 5(c), a finite tree | `theorem5_c_finite`: if the tree is finite, the traversal ends in `([], Y)` with `Y` the answers of all success leaves in left-to-right order (Lemma 8, `lemma8_finite_root`), and these are exactly the instances of the query in the model | `Theorem5Tree` | P\* (`TreeOk`, `Program.OkC`) |
| Theorem 5(c), an infinite tree | `theorem5_c_infinite`: the tree has a leftmost infinite branch, a node of it at every depth and all on one chain (`OnLeftmost`: an infinite subtree, and at every ancestor finite subtrees to the left of the way down; it exists because the tree is finitely branching, `finiteAt_of_kids`); every configuration of the traversal has a nonempty stack and a successor; every answer yielded so far belongs to a success leaf to the left of the branch, in left-to-right order, so none to its right (a node of the branch is never to the left of the stack, by (I3)); and every success leaf to the left of the branch is yielded after finitely many steps (`traverse_leftmost`: the configuration with the node of the branch on top has yielded exactly the leaves to its left) | `Leftmost` | P\* (`TreeOk`) |
| Theorem 5(d) | `theorem5_d_all`: the search configurations of a task `all(t : p(ū))` are exactly the configurations `(Ξ, Y)` of the traversal, with `A` the projections `tη` of `Y` (R-SEARCH is D-STEP, R-ALL-ANS is D-YIELD and the projection); `theorem5_d_all_exhausted`: it reaches the empty stack, where R-ALL-DONE or R-ALL-FAIL fires, iff the tree is finite; `theorem5_d_all_set`: then `A = { tη \| η ∈ Ans(p(ū)) }`. `theorem5_d_first`: for `once` and `if` the search configurations are those of the traversal before its first yield, so at an answer on top R-ONCE-YES / R-IF-YES take the first answer; `theorem5_d_no`: the empty stack, where the NO rules fire, is reached iff the tree is finite with no success leaf. Divergence is the remaining case. Stated for the task's own steps; by (e) the surroundings do not matter | `Consumers` | P (`theorem5_d_all`, `theorem5_d_first`), P\* (`TreeOk`) for the rest |
| Theorem 5(e) | `theorem5_e_local`, `theorem5_e_raises`: every rule that rewrites a task in search status is a `τ` step that leaves `Φ` and `M` as they are and applies with the same result whatever the other tasks, `Φ` and `M`; the decision to fail is taken only on the empty stack, whatever `Φ`; `TStep.other_unchanged`: a step of another task never changes the task; `theorem5_e`: a step of the searching task in one state is a step of it, with the same effect, in every state where it is the same task. So every interleaving takes a search through the same configurations | `Consumers` | P |
| Theorem 5(f) | `theorem5_f`, `theorem5_f_model`: for `Δ ⊆ Δ'` and a query `p(v̄)` well-moded in `Δ`, `p(v̄)` is in the model of `Δ'` iff it is in the model of `Δ`; as in the sketch, monotonicity one way, completeness (5(b)) in `Δ'` and soundness (5(a)) in `Δ` the other. That the tree and the answers are the same in every world holds by construction: `Node` and `AnswerAt` take no world. No groundness of `v̄` is needed | `Theorem5Tree` | P\* (`Program.OkC`, `InterpGround`, S-CALL takes exactly the variants of §1.7) |
| Theorem 5(f) of v0.12, and Lemma 7(b) of v0.12 | `theorem5_f_v12`: for `Δ ⊆ Δ'` and an atom whose inputs are values of `Δ`, it is in the perfect model of `Δ'` iff it is in that of `Δ`. Proved directly, as §4.3 does, and not by monotonicity or through completeness (the two routes that R34 shows to fail for v0.12): along the mode derivation of each clause every variable is made ground by an equation, a call (whose outputs come from its inputs, by induction), a built-in (B4) or an aggregate (`Program.AggValues`), so every value is one of `Δ`; the set `S` of an aggregate is the same in both worlds because the tuples of an atom with inputs in `Δ` are values of `Δ`. `lemma7_v12`: the extension of §3.6 is the perfect model of the empty world (its witnesses are the values without names); for an atom whose inputs have no names it agrees with the model of every world, and its columns have no names | `World12` | P\* (`Program.ClausesOk`, `DataWF`, `BuiltinsOk`, `Program.AggValues`, `Stratified`) |
| Theorem 4(a) | `theorem4_a_step`, `theorem4_a_raises`: a task at `@gpu all` and the same task at `tabled all` have the same transitions, with the same label, store, mailboxes and successor, and raise the same errors; R-TAB-ALL / R-GPU-ALL and R-TAB-FAIL / R-GPU-FAIL are one rule each (`LStep.bulkAll`, `Raises.bulkFail`). By construction, as the sketch says; it validates no backend. Over states (`theorem4_a_tstep`, `theorem4_a_halt`, `theorem4_a_bisim`): two states that differ only in the keyword of one task (`Swap`) have the same transitions with the same label and actor, into the same state after that task's bulk step and into two states that again differ only in the keyword after any other step, and they halt alike; so `Swap ∪ Id` is a strong bisimulation. The other tasks see the same binders, `Proc.bn` of the query being that of its continuation | `Theorem4` | P |
| Theorem 4(b), the collected set | `theorem4_b_answers`: when the depth-first search for `q(ū)`, `q` GPU-eligible, is exhausted with answers `Y`, the set `{ tη \| η ∈ Y }` is `A_fix = { tη \| ā ∈ ext(q), η = mgu(ū, ā) }` (`BulkAns`); `theorem4_b_collection`: so an exhausted `all(t : q(ū))` has collected exactly `A_fix` (with Lemma 6(c)), and R-ALL-DONE and R-TAB-ALL compare the destination with the same set value (Lemma 6(c) at the action level). Two steps the sketch passes over are explicit: `ext(q)` has no instance while the query has one (the model of an eligible predicate is the same at every instance, `ModelAt.inst_inv`), and an answer and a row give the same element (`subst_eq_of_agree`). The weak bisimulation is `Theorem4Bisim`, the next row | `Theorem4b` | P\* (`TreeOk`, `Program.OkC`, the root well-moded; `Eligible`; the binders of the reachable clauses closed, `Goal.BindersClosed`, which §1.9 gives for predicates without type parameters; `bulkExt` is `ext(q)`, the `InExt` of `LeastModel`) |
| Theorem 4(b), the weak bisimulation | `theorem4_b_forth`, `theorem4_b_back`: for the relation `𝓡` of the sketch (`AllBulk`: the task at `all(t : q(ū))` before its query or at a search configuration reached from the root, the same task at the bulk form, everything else the same), a step of the `all` side is a `τ` step of the search after which the pair stays in `𝓡`, or it is matched by the same step of the bulk side into the same state or into `𝓡` (R-ALL-DONE / R-ALL-FAIL by R-TAB-ALL / R-TAB-FAIL with the same set value, by 5(d) and the collected set); a step of the bulk side is matched by finitely many `τ` steps of the search and the same step (the traversal of a finite tree finishes from every configuration, `trav_finish`). `theorem4_b_traces`: so the two have the same traces (`WTrace`: the visible labels of finite executions). `theorem4_b_halt_forth`, `theorem4_b_halt_back`: they halt alike, `✓` never (the designated task is there), `δ` on one side iff on the other after the rest of the search (a set value of the bulk answers lets the `all` task move, `all_moves`, and a set value of the collection lets the bulk task move, `bulk_moves`); `theorem4_b_completed`: so they have the same completed traces, outcome labels included, `S_all ≈ₜᵣ S_tab` | `Theorem4Bisim` | P\* (as Theorem 4(b), the collected set; the tree finite for `back`) |
| Theorem 4(c) | `theorem4_c`: if the tree is infinite, every finite execution of the `all` side is matched by one of the bulk side with the same visible labels, the designated task stays at its query throughout (`theorem4_c_step`: it never reaches its continuation and never fails), and no state the `all` side reaches halts (`theorem4_c_live`, `theorem4_c_no_halt`). So `Tr(S_all) ⊆ Tr(S_tab)` and `S_all` has no completed trace. The auxiliary task `Ω` is not added to the syntax: what the sketch derives from `S_all ≈ S_Ω`, the inclusion and the silent loop, is proved of `S_all` itself | `Theorem4Bisim` | P\* (`TreeOk`) |
| Theorem 4(b) of v0.12 | `theorem4_b_answers_v12`: when the depth-first search for `q(ū)` is exhausted with answers `Y`, the inputs of `ū` have no names and `bulkExt q` is the perfect model of the empty world on rows of the column types, `{ tη \| η ∈ Y }` is `A_fix`. An answer is in the perfect model of the query's world (5(a) of v0.12), hence of the empty world (`lemma7_v12`), and its columns have no names; a row of `ext(q)` that unifies with `ū` is in the model of the query's world (`lemma7_v12`), so the tree has a success leaf with that answer or a divergent node (5(b) of v0.12), and a divergent node makes the tree infinite, which an exhausted traversal excludes. `theorem4_b_collection_v12`: an exhausted `all` has collected exactly `A_fix`. `theorem4_b_traces_v12`, `theorem4_b_completed_v12`: the weak bisimulation of `Theorem4Bisim`, the same traces and completed traces, through `collectsBulk_v12`. 4(c) needs no restatement: `theorem4_c` holds for every program, and by `Program.Divergent.not_finite` a divergent negated call or aggregate is one way for the tree to be infinite, the case where `all` loops and `tabled all` completes | `Theorem4v12` | P\* (`TreeOk`, `Program.OkC`, the root well-moded; `Program.AggSet`, `Program.AggValues`, `Stratified`, `Program.SubSearchOk`; the inputs of `ū` values without names; `bulkExt` the perfect model of the empty world, a reading below; the tree finite for the traces) |
| The outcomes of the sub-searches exist (§3.4) | `Program.leveled_subSearchOk`: for every program that satisfies the standing hypotheses, with stratified clauses, the program `P.leveled ℓ`, whose outcomes are taken level by level from the traversals, satisfies `Program.SubSearchOk` in every world. Level `n + 1` keeps the outcomes below `n` and takes the others from the traversals of level `n`; a traversal of a query of level `L` reads only outcomes below `L`, so each outcome is that of its traversal in the final program. Each level satisfies `Program.OkC` (`Program.outLev_okC`): the tuples its aggregates read come from typed queries, whose answers are ground and typed (Lemma 5(d)), so their values are typed (`Program.AggValues`). An aggregate's outcome is read at its canonical atom and serves every atom with that form: the traversal of the atom is that of the canonical atom renamed, with the same ground tuples. `theorem5_a_leveled`, `theorem5_b_leveled`: Theorem 5(a)(b) of v0.12 without the hypothesis on the outcomes, for the perfect model of the program itself | `Outcomes` | P\* (`Program.OkC`, `InterpGround`, the variants of §1.7, `Program.AggSet` for 5(a)(b), `Program.AggValues`, `Stratified`) |
| Theorem 3(a)(b) | `theorem3_a`: in a well-typed state, a task whose head is a bind `w := u` owns `w`, which is a concrete `φ!`, and `Φ(φ) = None`; it establishes the premise of R-BIND rather than presupposing it, as Theorem 2 needs. `theorem3_b`: each `φ` with `Φ(φ) = None` has exactly one owner, a task of the state holding `φ!`. `theorem3_no_second_bind`: a future that is not `None` is held by no task. All three from the ownership invariant alone (`WTW.own`, `WTW.disjoint`, `WTW.empty`); `theorem3_a_reach`, `theorem3_b_reach`: the same in every state reachable from a well-typed state, by Theorem 1 | `Theorem3` | P for well-typed states; P\* in reachable states (the hypotheses of `theorem1_closed_star`: `Program.Ok`, `DataWF`, `ExtClosed`, `VariantsClosed`) |
| Theorem 2 (progress) | `theorem2`: in a well-typed state (`WTW`) whose tasks have their `ν`-binders apart, a task in status `run` or `srch` has a transition with a program label. `progress_run` by cases on the head of the process, as the sketch does: R-END, R-PAR and R-SPAWN with fresh identities, R-NEWC and R-NEWF (the binder is outside `dom Δ` by typing, hence unallocated, and apart from the other tasks' binders by the hypothesis), R-EXISTS, R-QUERY, R-TAB-ALL / R-GPU-ALL or their failures, R-UNIFY or R-UNIFY-FAIL (`mguExists`), R-PROC, send, receive and wait by Lemma 9 and closedness (`WTW.chan_pos`, `WTW.fut_pos`), R-IN on an inhabited external type, and R-BIND by Theorem 3(a). `progress_srch` from the search invariant: the query is realized, every branch is well-moded (`lemma5_trav`), an exhausted stack ends the query (R-ONCE-NO, R-IF-NO, R-ALL-DONE / R-ALL-FAIL), an answer is a ground instance of the arguments and is taken (R-ONCE-YES, R-IF-YES, R-ALL-ANS), and any other branch steps by Lemma 5(b). `theorem2_dead`: so R-HALT-δ leaves no task running or searching | `Theorem2` | P\* (`Program.Ok`, `VariantsExist`, and five readings: `State.BindersApart`, `ProcVariantsExist`, `SetValuesExist` for the canonical order of §1.2, `BulkSetsExist` for Lemma 7(a), `ExtInhabited` for §3.2; see `RegressionProgress` for the first; and `State.V12`, the fragment of v0.12, since `0.3.30`: that v0.12 steps keep a state in it is register D17) |
| Theorem 3(c) | `theorem3_c`: in a fair maximal execution from a well-typed state, a task that is in status `waitf(φ)` in every state from some point on sees `φ` unresolved, with exactly one owner among the tasks of that state, at every such point. Executions with actors (`AExec`: states, and a transition with its label and actor between consecutive ones, finite or infinite); maximal: infinite, or its last state has only input transitions (halted or waiting, §3.2); fair: clause (ii) of §3.7, strong fairness for waking (clause (i) is not used). The proof is the sketch's: resolution is stable in a well-typed state (`TStep.store_stable`: R-ERROR poisons only what the task owns, Lemma 2(iii), and that is unresolved by the ownership invariant); once `φ` is resolved R-WAKE stays enabled for the waiter, so fairness makes it fire in an infinite execution, and in a finite one the last state would have a transition that is not an input | `Theorem3c` | P\* (the hypotheses of `theorem1_closed`: `Program.Ok`, `DataWF`, `ExtClosed`, `VariantsClosed`) |
| Corollary 1.1 | `corollary1_1`: let the entry configuration `Δ ⊢ S` have task `i` at `q(ē) . P`, typed under an all-`ᵘ` context whose domain the entry variables `x̄ : τ̄` enumerate. Take any tracked execution prefix that returns at `⟨r̄ₙ ; 0⟩` (`TExec`, steps of other tasks interleaved). Its final state is well-typed under a world `Δ'` that extends `Δ`, and the task stands at `P[x̄ ↦ r̄ₙ]`. With the return map `θ = [x̄ ↦ r̄ₙ]`, every output actual `u` gives a variable-free `uθ` of its type under `Δ'`, and `θ` realizes `Γ ⊕ g(out(ē))` under `Δ'`. No maximality is assumed. *Tracking:* a step of `i` carries the tracked call `⟨r̄ ; B⟩`, which represents `B ▹ P[x̄ ↦ r̄]`, by a step of the body (`BStep`, which names the substitution it applies to the process and to `r̄`) under the freshness convention, and it is the task's step to the represented process (`OwnStep`). *Invariant:* the sketch's (`CInv`: `Oₖ;Γₖ;Δₖ;Πₖ ⊢ Bₖ` with `Oₖ = vars(out(ē)[x̄ ↦ r̄ₖ])`, and `Γₖ;Δₖ ⊢ r̄ₖ : τ̄`), kept by every rule (`TGood.own`: Lemmas 1, 4(iv), 5, (U2), (U3), F1 for the tuple) and by the steps of other tasks (`TGood.other`). Its world is that of the state: computed for R-NEWC and R-NEWF, from Theorem 1 otherwise. At the return, (end) under an all-`ᵘ` context leaves no obligation. `bstep_sound`: a step of the body is a step of `B ▹ Q` that applies its substitution to `Q`, when the binders of `B` and what the step introduces are apart from `Q`; with `TExec.star`, tracked executions are executions. *Lifting (L1)–(L3)*, `Lifting`: a step of the represented process, with a body that is not `0` and returns, is a step of the body that applies its substitution to the continuation (`lstep_body`), so every step of the task but R-ERROR is a step of the call, its new variables fresh for the process but maybe not for the tuple (`tstep_own`, `UOwnStep`). `UExec.lift`: every execution prefix of that kind has a tracked one through the same states. The specification lifts by choosing another new variable, the same task up to a renaming; with tasks as raw terms, the mechanization instead moves the variables of the tuple that occur neither in the body nor in the continuation above every variable in sight before each step (`Subst.apart`, `RExec`), which leaves the represented task as it is and keeps the invariant (`TGood.reapart`: the obligations lie in the body, `Typed.obl_vars`); the two tuples agree on every variable of `P`. `corollary1_1_every`: the conclusions for every execution that returns, for the return map of the lifted tracking. (L2), uniqueness up to renaming, is not needed for them and not mechanized | `Corollary11`, `Lifting` | P\* (`Program.Ok`; for `tstep_own` the conditions of §1.7 under which `(B ▹ P')θ' = Bθ' ▹ P'θ'`: the binders of the body apart from the continuation, no promise variable in it, the substitutions of the body's steps leave the binders of `P` alone) |

Theorem 1 covers every rule of the step relation: R-NEWC, R-NEWF, R-EXISTS,
R-UNIFY, R-SEND, R-SEND-BLK, R-OUT, R-RECV, R-RECV-EMPTY, R-IN, R-BIND,
R-WAIT-READY, R-WAIT-SUSP, R-WAKE (three forms), R-PROC, R-QUERY, R-SEARCH,
R-ONCE-YES, R-IF-YES, R-IF-NO, R-ALL-ANS, R-ALL-DONE, R-TAB-ALL and
R-GPU-ALL (`lstep_preserves`); R-END, R-PAR, R-SPAWN, and R-ERROR with its
raising rules R-UNIFY-FAIL, R-WAIT-ERR, R-ONCE-NO, R-ALL-FAIL, R-TAB-FAIL
and R-GPU-FAIL (`tstep_preserves`); R-HALT with `✓` and `δ` (`theorem1`).
The frame lemmas (`WTW.update_task`, `update_mbox`, `bind_fut`,
`remove_poison`, `split_task`, `new_chan`, `new_fut`) and the typing lemma of
each rule (`typed_ex_step`, `typed_unify_step`, `typed_value_step`,
`typed_answer_step`, `typed_all_done`, `typed_bulk_all`, `typed_proc_step`)
are in `PresAux`.

### §4.5, regression cases

R1–R27, R29 and R30 are checked examples, in `Regression` (static layer),
`RegressionDyn` (dynamic layer) and `RegressionTP` (type parameters and
integer literals), each before the proofs that depend on it. R35, R37, R38, R39 and
the dynamic half of R36 (v0.13) are in `RegressionDyn13`, before Lemma 11; R36's typing
half comes with the configuration typing of v0.13. R28 is checked
with Lemma 10(c) in `Instances`, for `k = 4`: the chain satisfies the rule on
groups (`r28_wf`), `Inst` from `d₁` at `int` is one pair per declaration
(`r28_inst`, `r28_inst_all`), and the type argument of `dᵢ₊₁` has `2^i`
occurrences of `int` for every `i` (`r28_ints`).
R25 is checked in both columns: `⟦int::div⟧` has no tuple `(1, 0, v)`,
`int::div(1, 0, ·)` has no completion, and the traversal of `p25(x)` is
exhausted without an answer (`trav_p25`, `RegressionDyn`); and no `p25(v)` is
in `M_{Cls,Δ}`, in any world (`FxB.R25.not_model`, `RegressionBulk`, since
2026-12-15, on the least model of `LeastModel`). R12's ground clause instance
`p12(0) :- item(1)` puts `p12(0)` into the model (`FxB.R12.model`). R31 and R33 are
checked in `RegressionV12`, R32 in `RegressionPerfect` (since 2026-12-16, on the perfect
model of `Perfect`): `late(1)` is in the model and its traversal infinite, so the node
`¬late(1)` is divergent, steps to itself only, and `nlate(1)` is not in the model. R34 is
not checked on its program: its claim (the set `S` is the same in a smaller and a larger
world) is an instance of `theorem5_f_v12` for every program, proved by the direct route
that R34 asks for. R23 (restated
in v0.10) is checked as: ascriptions are removed before §3 and §4 (§1.3), so
the three calls are the one call `set::card({}, n)`; both instances
`+set(int) × −int` and `+set(string) × −int` type it ((query)), the
completion `(0)` is typed at the `−` position of both ((B4)), and S-BUILTIN
gives the call exactly one successor, which no instance enters; the rejection
of the unascribed call by §2.7 is not modelled. R24 is checked as: the single
child of `ord::lt(1, 2)` is `⟨r, G⟩`, and `ord::lt(2, 1)` has no child.

R26 is checked as: `α ↦ ch(int)` is an instance substitution (and not for a
name-free `⋄α`); the query `len(cons(c, nil), n)` is typed at that instance in
the world `c : ch(int)` and at the plain `len` it is not; the variant of the
second clause at that instance has the binders `(∃h:ch(int))
(∃t:list(ch(int)))`, is well-typed in every world (`R26.variant_typed`) and
is a well-typed pure clause of the instance of the signature, both directly
and by Lemma 10(a) (`Instantiate`); the variant with `α` left in its binders,
applied to the call's arguments, is not typed in that world. R27 is checked
as: `4/2` is the term `int 2` (a rational with denominator 1 has no other
term, `¬ … ⊢ rat (4/2) : τ`); the task is typed, R-EXISTS and R-UNIFY lead
to `outq⟨2⟩ . 0`, which (send) types because `int 2 : rat`, and every typing
of the reduct needs `int 2 : rat`. R29 is checked as: `ord::lt(1, 2)` and
`set::to_list({1, 2}, l)` are typed at `int` and at `rat`; their completions
`()` and `(cons(1, cons(2, nil)))` are computed by `Program.completions`,
which has no type argument; the completion is typed at `list(int)` and at
`list(rat)`; the S-BUILTIN step of `set::to_list` is one step whatever the
instance; and the rational `1` is not a term of any type. R30 (v0.10.1) is
checked as: the state with the task `⟨(νc:⋄α, 1) c(y) . (∃x:⋄α) (x = y) . 0,
run⟩` is well-typed under `Δ = ∅` with only "every type in `Δ` is closed"
(`R30.wt`); it is not well-typed in the sense of v0.10.1 under any world
(`R30.not_wtc`); R-NEWC takes it to a state (`R30.step`) that no world of
closed types types (`R30.not_wt_closed`, from `R30.not_typed_closed`, under
any context); and without the closedness of `Δ` the successor's task is
typed in the world `c : ch(⋄α)`. That dropping every closedness condition
restores preservation is, in general, Theorem 1 for `WT` (`theorem1'`).

## Specification v0.12 (register D4, in progress)

What holds of negated calls and aggregates so far (0.2.40 to 0.2.44), in the order of the
plan (`plans/0.3-w5-d4-proofs.md` in the project, outside the repository):

- **Goals** (§1.4): `Goal.neg`, `Goal.agg` with `AggKind`; the tuple variables of an
  aggregate are binders of its atom only (`Subst.eraseL`).
- **Typing** (§2.4): (p-not) and (p-agg) are `PTyped.neg` and `PTyped.agg`, with `AggRes` for
  `res(agg, τ̄)`; (p-agg) asks, as §1.4 does, that the tuple variables be pairwise distinct.
  Weakening, obligations (Lemma 2ₚ(o)), substitution (Lemma 1, `PTyped.subst_gen`),
  composition (Lemma 2ₚ(p)), strengthening, renaming and Lemma 10(a) hold with them. The
  binders of a typed goal are no longer pairwise distinct (an aggregate's continuation may
  bind a tuple variable's name again); what the exit contexts need, and what holds, is
  `Goal.ExApart` (the binder of each `∃` is not bound again in its scope).
- **Search** (§3.4): S-NOT and S-AGG with their three cases each (`SStep`, `HChild`); a
  divergent branch steps to itself (R31, R33 checked). The outcome of a traversal of the
  levels below is a parameter of the program (`negates`, `collects`, `aggregate`), as the
  completions of built-ins are: the rules are defined level by level (§3.4), and a
  hypothesis that comes with the perfect model will say that the parameters are those
  traversals. They are read with the instance erased and, for an aggregate, at the atom
  with its tuple variables numbered (`canonAtom`), so Lemma 10(d), the renaming of the
  traversal and Lemma 6(a) need nothing new.
- **Lemma 5**: (a), (b) both parts, (e1), (e2), (e3) hold for v0.12 programs. Preservation
  across S-AGG needs that `agg(S)` is a value of `res(agg, τ̄)`: `Program.AggTyped`, a
  standing hypothesis in `Program.Ok` and `Program.OkC` as (B1)–(B4) are for built-ins
  (true of every program without aggregates, whose `aggregate` is never defined), and a
  hypothesis of `lemma5_b_progress` and its two forms. Since 0.2.47 it is asked only of
  aggregates typed as (p-agg) and S-AGG give them (tuple variables new, distinct, made
  ground by the atom and its only variables), and `Program.leveled_okC` proves it for the
  outcomes of the sub-searches.
- **The model relative to the outcomes** (`LeastModel`, `Witness`, `Completeness`): a
  negated call holds where the traversal of its atom is exhausted without an answer
  (`Program.NegHolds`), an aggregate where its group is ground and the traversal of its
  atom is exhausted with tuples `S` whose `agg(S)` is the destination (`Program.AggHolds`).
  Relative to these, **Theorem 5(a) and 5(b) hold as stated**: every answer is in the model,
  and every atom of the model is the answer of a path to a success leaf (the lifting passes
  S-NOT and S-AGG; a sized aggregate counts two steps, for the equation S-AGG leaves).
  Theorems 4 and 5 otherwise unchanged.
- **Lemma 7** is the statement for eligibility as v0.11 has it (§3.6 there): `Eligible`
  asks that reachable clauses be positive (`positive`).

- **The perfect model** (`Perfect`, 0.2.43): stratification by levels (`Stratified`), the
  model built level by level with negated calls and aggregates read in the levels below
  (`Perf`, `PerfectModel`); it is a fixpoint read in itself (`PerfectModel.fixpoint`: the
  two conditions of §3.4 may be read in the model itself) and the least model of v0.11 for a
  program without the two goals (`PerfectModel.positive`). R32 is checked on it
  (`RegressionPerfect`).
- **Theorem 5(a) and (b) for the perfect model** (`Theorem5Perfect`, 0.2.43), under the
  hypothesis that the outcomes of the sub-searches agree with the model where the rules
  read them (`Program.OutcomesAgree`) and that `agg(S)` is a function of the set
  (`Program.AggSet`): every answer is in the perfect model; an atom of the perfect model is
  the answer of a success leaf **or the tree has a divergent node**, the dichotomy of v0.12's
  Theorem 5(b); a finite tree has none, so there completeness is unconditional. The R32
  fixture satisfies the hypothesis with its true outcomes.
- **The hypothesis proved by levels** (`Theorem5Levels`, 0.2.44): if the outcomes are those
  of the reference traversals (`Program.SubSearchOk`), they agree with the perfect model
  (`outcomesAgree_perfect`), by induction on the levels as §4.3 argues; so **Theorem 5(a) and
  (b) of v0.12** hold (`theorem5_a_v12`, `theorem5_b_v12`). For this the model reads a negated
  call or an aggregate at the instance of its call (`Interp` is of atoms at a `Ref`), and so
  do S-NOT and S-AGG (before 0.2.44 they read the outcome with the instance erased); that the
  outcome does not depend on the instance is part of `VariantsUniform` (Lemma 10(d)).

- **Theorem 5(f) and Lemma 7(b) of v0.12** (`World12`, 0.2.45): world independence of the
  perfect model for atoms whose inputs are values of the smaller world (`theorem5_f_v12`),
  proved directly; the extension of §3.6 is the perfect model of the empty world, whose
  values have no names, and agrees with the model of every world (`lemma7_v12`). Neither
  rests on the traversals.

- **The outcomes of the sub-searches exist** (`Outcomes`, 0.2.47): §3.4's "the rules are
  well-defined, level by level", as a construction (`Program.leveled`) whose outcomes are
  those of its traversals (`Program.leveled_subSearchOk`); with it Theorem 5(a)(b) of v0.12
  hold without the hypothesis on the outcomes (`theorem5_a_leveled`, `theorem5_b_leveled`).

With this, register D4 is done in Lean. Lemma 7(a), finiteness and computability, stays
outside Lean as it did for v0.11.

- **Theorem 4(b) of v0.12** (`Theorem4v12`, 0.2.46): a terminating `all` collects what
  `tabled all` and `@gpu all` read from the perfect model of the empty world, and the two
  have the same traces and completed traces; the weak bisimulation of `Theorem4Bisim` is
  now stated for any program that satisfies `CollectsBulk`, and v0.11 and v0.12 each prove
  it.

## Hypotheses and readings made explicit

"States": the specification says it in the statement or its proof.
"Convention": it follows from a convention of the specification (α-renaming,
well-formed judgments, identification of tasks up to renaming).
"Silent": the specification does not say it.

### Static layer (steps 1–3)

| Reading or hypothesis | Where | Specification |
| --- | --- | --- |
| Well-formedness of a judgment (`O ⊆ dom Γ`, `dom Γ ∩ pv(Π) = ∅`) is a separate predicate `WF`, not part of `Typed`; each lemma has a companion `…_wf` that the result is well-formed | `WF`; `lemma1_wf`, `lemma2_i_wf`, `lemma3_wf`, `lemma4_i_wf` | Convention (§2.1: every judgment is well-formed) |
| The scope conditions of Lemma 2(ii) on the continuation (`O_P ⊆ dom Γ`, free value variables in `dom Γ`) are not hypotheses of `lemma2_ii`: the raw judgment is derivable without them, and they are exactly what makes the conclusion well-formed (R9 is checked that way) | `lemma2_ii` | States them as hypotheses; unnecessary for the raw typing statement |
| "Normal exits" are an inductive relation on the body and its entry contexts (`Exit`, `PExit`), not the leaves of one derivation; the `_strong` forms let the continuation assume the body's obligation ground at the exit | `lemma2_ii`, `lemma2_ii_strong`, `lemma2p_p`, `lemma2p_p_strong` | States (exits in the statement; the ground obligation at the exit in the sketch) |
| The capability substitution is injective on the whole of `dom Π` and compatible with `Γ` (`CapSubstFor`), its image is `PCtx.IsImage`, and the binders of `B` are apart from the image | `lemma2_i` | States (R22); binder freshness by convention |
| In Lemma 4(iv), injectivity of the promise substitution is derived from the premise of (proc) that the promise actuals are pairwise distinct | `paramCSubst_inj`, `lemma4_iv` | States (sketch of Theorem 1) |
| "Fresh variant" in Lemma 4(iv) is three premises: parameters apart from `Γ` and `pv(Π)`; value binders of `B` apart from `Γ`, `pv(Π)` and the binders of `P`; bound names of `B` apart from `Δ`, `Π` and the bound names of `P` | `lemma4_iv` (`hys`, `hbv`, `hbn`) | States "fresh variant" and the ▹ side conditions of §1.7; the mechanization spells them out |
| `Δ` is a world: `World D Δ := D.ext.Le Δ`. Finiteness of `Δ` is not a hypothesis of (iv); it enters only through the existence of a variant satisfying the freshness premises (R7) | `lemma4_iv` | States |
| Lemma 4(ii): "extended by variables not occurring in `P`" is read as "not bound in `P`". A new variable cannot be free in `P`, because the free variables of `P` are in `dom Γ` | `lemma4_ii` (`hbv`), `lemma4_ii_names` (`hbn`) | States; the two readings agree for a typed `P` |
| Lemma 3: the binders of `B` are apart from the extended context `Γ` (the variables of `t` included) | `lemma3` (`hbv`) | Convention (§2.1, freshness by α-renaming) |
| Lemma 4(i): the value binders of `P` are apart from `dom Γ'` | `lemma4_i` (`P.BindersApart Γ'`) | States (capture-avoiding convention in the definition of a realization; R11) |
| Lemma 4(i) is proved from one general substitution statement (`Typed.subst_gen`) and not by the three-step bridge through Lemma 1 | `SubstLemma` | A different proof of the same statement |
| Lemma 9: the hypothesis "`v` is ground" is not needed; a term typed in the empty context is variable-free | `lemma9_ch`, `lemma9_fut`, `lemma9_set` | States it; unnecessary |

### Dynamic layer (step 4)

| Reading or hypothesis | Where | Specification |
| --- | --- | --- |
| `MguTyped D`: the mgu of terms typed at the same types is type-preserving, (A3). A premise of the unprimed statements of Lemma 5, of the unifier instances of Lemma 4(iii) and of Theorem 1, and **proved**: `mguTyped` (`Unify`); each of those statements has a primed form without it. Together with the mgu convention (`IsMgu.dom`, `IsMgu.rng`) it gives admissibility, `IsMgu.admissible'`. Proof: a Martelli–Montanari induction constructs one mgu whose bindings are made between terms of one type, and `TyPres.of_mgu` transfers type preservation to every `IsMgu` of the problem (the two mgus are instances of each other, and `θ` sends each residual variable of the constructed mgu to a variable of the same type) | `ConfigTyping`, `Unify` | States, by reference to "the standard argument for many-sorted unification" (§4.2, after (A3)). The term language is not literally many-sorted (the empty set value has every set type). The proof never needs the type of a term to be unique: its invariant (`TyEq`) gives each equation *some* common type, and the only uniqueness used is that of a variable's type in `Γ`, so the empty set value needs no special case |
| `MguExists`: unifiable terms have an mgu. **Proved**: `mguExists` (`SearchProgress`), from `exists_mgu` (`Unify`) for lists of terms. Set values are decomposed like constructor terms of their length; the occurs check is a size argument (`Term.occurs_no_unifier`) | `SearchProgress`, `Unify` | Convention (the mgu convention before Lemma 1; §1.7, occurs-check unification) |
| `IsMgu θ t̄ ū`: unifier; `θσ = σ` for every unifier `σ`; domain and range variables among those of the problem; range apart from the domain | `Dynamic` | States (convention before Lemma 1) |
| `Program.Ok`: environment names are channels and finitely many; every clause *variant* is well-typed; `ext(p)` consists of typed tuples of constants; the table of built-ins satisfies (B1)–(B4) (`BuiltinsOk`, see "Built-ins" below). Clause variants are parameters of `Program` (`predVariants`, `procVariant`). Since 2026-12-11 "a variant of a well-typed clause is well-typed" is **derived**: `Program.OkC` states the hypotheses on the clauses as written, with the variants that the rules take being those clauses renamed by bijections of the variables and of the names (the names of `Ext` left alone) at an instance substitution (`Program.VariantsOf`), and `Program.OkC.ok` gives `Program.Ok` by the renaming lemma (`Typed.ren`) and Lemma 10(a) | `ConfigTyping`, `Rename` | Standing hypotheses of §4; invariance of typing under renaming is a convention (§2.1, used in the proof of Lemma 4(i)), proved here; (B1)–(B4) are conditions that §1.8 states for its table |
| Tasks are raw representatives. R-NEWC and R-NEWF allocate the binder's own name and require it unallocated and not `ν`-bound in another task; R-EXISTS and S-EXISTS rename the binder to a variable that does not occur in the task or branch; R-PROC and S-CALL take a variant apart from the task or branch, with bound names unallocated. Theorem 1 is about this step relation. Since 2026-12-11 the choice of representative is shown not to matter: renaming a task's variables by a bijection, in its process and its status together, and the names bound in its process by a bijection that fixes the world, keeps `Δ ⊢ S` (`WT.ren_task`), so Theorem 1 holds for every representative (`theorem1_ren`). For a search status this needs the traversal to be equivariant (`Trav.ren`), and with it two facts about the parameters of `Program`: a renaming of a list of variants is a list of variants (`VariantsRen`), and the interpretations of the built-ins consist of values (`InterpGround`). The variants of §1.7 as a relation satisfy the first (`clauseVariants_ren`) | `LStep`, `SStep`, `RenameTask` | Convention (§3.1: tasks are identified up to renaming; "the binder can be α-renamed"), proved |
| The search invariant is exact reachability, `Trav P p ū (Ξ, Y)`, not agreement "up to `≐`". R-QUERY, R-SEARCH and R-ALL-ANS move the status along the traversal itself, so Theorem 1 needs neither Lemma 6(a) nor Lemma 8 | `SearchInv` | States it up to `≐`; without the quotient the exact form is the one that the rules preserve |
| Theorem 1 does not use Lemma 4(iii). A task is typed under some all-`ᵘ` context (§4.1), so the proof uses Lemma 1 with (U2)/(U3) directly. The case R1 (a variable fresh for the task but not for the context) is handled by restricting the context to the variables of the task (`Typed.restrictL`) instead of choosing another representative | `PresAux` | The sketch cites Lemma 4(iii); a different proof of the same statement |
| The signature of a query is taken from the typing derivation, because a built-in has a signature for every instance of its schema (`lemma5_a_sig`) | `PresAux` | States ((query) admits any instance, §2.3); no effect on any statement |
| R-SPAWN: the new task is typed under the spawner's context, not the empty one | `tstep_preserves` | States "the empty value context"; task typing only asks for some all-`ᵘ` context |
| Lemma 5(b), "an S-rule applies", needs that unifiable terms have an mgu (`MguExists`, proved: `mguExists`) and that fresh variants exist (`VariantsExist P`, a hypothesis because clause variants are a parameter of `Program`); `lemma5_b_progress'` has only the second. Since 2026-12-11 the second is **proved** for the variants of §1.7 as a relation (`clauseVariants`): one renaming, built from transpositions, moves every variable of the clauses outside any finite set (`Ren.apart`, `variantsExist_of_clauses`), and `lemma5_b_progress_clauses` has no hypothesis | `lemma5_b_progress`, `lemma5_b_progress'` | Convention (the mgu convention; §1.7 and §2.1 for fresh variants) |
| Lemma 5(c) and (e1): a node is given by its path in `Node`, a path with history by `Star (HChild P)`; (d) by `Star (Move P)` | `Search` | States |
| Lemma 5(e3): "the path supplies a well-typed ground instance of the clause" is a proof tree, `Holds`, by induction backwards along the path: a body is evaluated in an environment that maps each parameter to the actual under the later unifiers (`Subst.zip` composed with them), not substituted, so that later variants need not be apart from earlier unifiers; an `∃` binder is given the final instance of the variable its S-EXISTS step chose, the entry of `σ_π` at that position (`lemma5_e2_intro`). That each instance is ground follows from (e2) for terms whose variables occur in the tuple or the history (`lemma5_e2_terms`); that every free variable of a goal on the path does so (it was introduced by the query or an S-EXISTS step) is not formulated, since goals carry no record of their free variables. The binders of a goal are apart from the variables an S-UNIFY step binds (`WM.unifyApart`), from the variable an S-EXISTS step chooses and from the clause body an S-CALL step inserts (its premises), which makes substitution and evaluation commute (`Holds.of_subst`, `Holds.thread`) | `Witness` | States (§4.2, Lemma 5(e3); "ground" through (e2)) |
| Lemma 6(c), action: two canonical listings of one set are equal only if `≺` is a strict total order on its elements. The development keeps `Program.lt` a parameter without properties, so the action level takes `Program.StrictTotalOn` of the collected values `{ tη \| η ∈ Y }` as a hypothesis | `lemma6_c_action`, `canonical_unique` | States that `≺` is total on the name-free values of each type (§1.2), and `all` asks for a name-free element type |
| Lemma 8, second part: "the subtree of `N` is finite" is one list holding every node below `N` (`FiniteAt`); "in finitely many steps" is a `Star` of the traversal, which is finite by construction. The success leaves `l₁, …, lₘ` with their answers are a list `A` with the paths in left-to-right order, each with its answer substitution, exactly the success leaves below `N` (`Leaves`). The infinite case is stated for every finite sequence of steps from `(N :: Ξ, Y)`, as an invariant, in place of the coinductive argument | `Traverse` | States, with "finitely many steps" and a coinductive sketch |
| Lemma 4(iii-a): finiteness of `Γ'` and `Π` is a list that covers `dom Γ'` and `pv(Π)`; the premise `x' ≠ x` of R-EXISTS is not needed for the lifting | `lemma4_iiia`, `lemma4_iii_exists` | States (finite contexts, §2.1) |
| Lemma 4(iii-b), new variable: `x''` is not a promise variable, `Π(x'') = none` | `lemma4_iiib_newvar` | Convention: (iii) is about a runtime task, where `pv(Π) = ∅` (§4.2, "Mixed contexts"); the Lean statement is for an arbitrary `Π` |
| Lemma 4(iii-b), the equations `P₁ρ[x ↦ v] = P₁(ρ, x ↦ v)` and `(P₁ρ)θ = P₁(ρ ; θ)`: the binder is outside `dom Γ'` (value, new variable); the binders of `P₁` are apart from `dom Γ'` and `P₁` is typed under a context with the domain of `Γ` (unifier) | `lemma4_iiib_value`, `lemma4_iiib_newvar`, `Realizes.subst_seq` | States for the value case (R11); convention for the unifier case |
| Lemma 4(iii-b), unifier: the general form is for any continuation context with the entries of `Γ` whose ground variables have variable-free images (`Realizes.seq`); (unify) is covered whether or not a side is ground | `Realize` | States the instances |

### Built-ins (§1.8)

| Reading or hypothesis | Where | Specification |
| --- | --- | --- |
| The table of built-ins is a **parameter**: schemas `Decls.builtinSig`, interpretations `⟦b⟧` as `Program.interp`, completions as `Program.completions`. Every result is proved for every table that satisfies (B1)–(B4); no proof has a case for a particular built-in (the case of a call of a built-in is `WM.builtin`, from (B4) alone). `member` is an instance (`member_ok`), the fixture's table with `member`, `set::card`, `ord::lt` and `int::div` satisfies the conditions (`fixture_builtins_ok`), and so does the table of `RegressionTP` with `ord::lt`, `set::to_list` and `int::add` (`fixtureT_builtins_ok`) | `Typing`, `Dynamic`, `ConfigTyping`, `Builtin` | States the table and the conditions; the mechanization abstracts the table so that a new built-in adds no case to a proof |
| Built-in symbols and declared symbols are two constructors of `PredSym` (`builtin b`, `user p`); the reservation of `member` and of the qualified names is this separation. S-CALL is stated for `user p` only, so dispatch is disjoint by the shape of the rules | `Syntax`, `Dynamic` | States (§1.1, §3.4 "Dispatch is disjoint") |
| Schemas: types with numbered type variables (`STy`); an instance replaces every variable by a name-free type (`IsInstance`). Name-free is the complement of `Ty.HasNames`, the least fixpoint of "`ch`/`fut` reachable through set types and constructor signatures" | `Typing` | States (§1.2, §1.8) |
| (B1) is `BuiltinOk.nameFree`. (B2): the completions are a function to finite lists, and `BuiltinOk.complete` says the list holds exactly `C_b(v̄)` as defined from `⟦b⟧` (`Program.Completes`); computability is not expressed, a Lean function being the representation. (B3) holds by construction: `completions b v̄` takes no state, world, schedule or time. (B4): `⟦b⟧` and the completions take no instance, so "the same completions under every instance" holds by construction; `BuiltinOk.typed` is the other half, stated in every world `Δ` (with (B1) the world is immaterial). Only (B4) enters a proof so far (Lemma 5(b)); (B1), `complete` and `sorted` are for the statements not yet formulated (Lemma 5(e3), Lemma 8, Theorem 5) | `ConfigTyping` | States (B1)–(B4) |
| **Canonical order of completions.** S-BUILTIN enumerates the list `P.completions b v̄` in its order. `BuiltinOk.sorted` says the list ascends strictly in `≺` of tuples (`List.Pairwise (List.Lex P.lt)`; for a strict order this makes it duplicate-free) whenever the inputs are values in the sense of §1.3 (`Program.IsValue`: set values in canonical order). The proofs about typing and preservation use membership only. `≺` is the parameter `Program.lt`; `Program.canonical` (set values, R-ALL-DONE) is now defined from it, `vs.Pairwise P.lt`, instead of being a separate abstract predicate | `Dynamic`, `ConfigTyping` | States (`w̄₁ ≺ … ≺ w̄ₖ`, tuples ordered lexicographically, §1.2) |
| "`v̄ = in(ū)` are values" in S-BUILTIN is `varsL (in(ū)) = []`. Terms of the development may list a set value in any order (typing does not ask for the canonical order, `Syntax`), so the order condition of `sorted` is stated for `IsValue` inputs and not made a premise of the rule; otherwise a typed, realized call with a set value listed out of order would have no step | `Dynamic` | States "values"; the mechanization does not identify a set value with its canonical listing |
| `in(ū)` and `out(ū)` are `pick .inp` and `pick .out` of the modes of the schema, the same for every instance (`Schema.inst_modes`); `(out(ū) = w̄) . G` is `Goal.eqs`, one equation per `−` position in order, and `G` itself for a test | `Typing`, `Dynamic` | States (§2.1 Notation, §3.4 after S-BUILTIN) |
| The fixture's `ord::lt` compares integer literals only, with the fixture's `≺` (numeric order); its `set::card` takes the length of the listed elements, which is the cardinality for a set value of §1.3 | `RegressionDyn` | A fixture, not the table of §1.8; it only has to satisfy (B1)–(B4), which `fixture_builtins_ok` checks |

### Type parameters (§1.9, §4 "Type parameters", v0.10 and v0.10.1)

| Reading or hypothesis | Where | Specification |
| --- | --- | --- |
| **The instance of a call is recorded at the call.** `PredSym.user`, `Action.call` and `Action.spawn` (and so `once`, `if`, `all`) carry a `Ref`: the symbol and an instance substitution. The signature at the call is the instance of the declared one, `Schema.inst sig p.inst` (`HasPredSig`, `Decls.HasProcSig`); the variants of S-CALL and R-PROC are taken for the `Ref` (`predVariants`, `procVariant`). A program text has the identity at every call (`Ref.plain`), and `Pσ` composes a recorded `σ'` with `σ` (`σ'σ`, `Inst.comp`). | `Syntax`, `Typing`, `Dynamic` | States: "a fresh variant in R-PROC or S-CALL is a variant of that instance", the instance at which the call is typed (§4 "Type parameters"). The state of §3 carries no instance, so the mechanization puts it in the syntax; see remark 1 below |
| Data declarations: the parameters in the argument types of a constructor are those of its declaration (`Decls.DataWF`). Hypothesis of Lemma 10(a) and (b); it enters through (con) and through the constructor argument types of a reachable instance in `Ty.HasNames` | `Instantiate`, `Closed` | States (§1.9, "no other parameter occurs on its right-hand side") |
| The payload types of `Ext` are closed (`Decls.ExtClosed`). Hypothesis of `ProcClauseOk.inst` (a procedure clause is typed under `Δ₀`) and of Lemma 10(b) | `Instantiate`, `Closed` | States (§1.9: payload types of `Ext` are closed) |
| (con) and (const): the instance of a constructor is the one that its result type `δ(τ̄)` gives (`instOf`, `Decls.ConInst`); by `DataWF` a constructor has no other parameter | `Typing` | States (§2.2, §1.9) |
| Integer literals: an integer constant has the types `int` and `rat` (`ConstTy.int`, `ConstTy.intRat`), a rational constant with denominator other than 1 the type `rat` only (`ConstTy.rat`). A literal such as `4/2` is the term `int 2`: normalizing literals is a matter of the front end | `Typing`, R27, R29 | States (§1.2, (lit): the values of `rat` include the integers) |
| Well-formedness of written types (§1.9: set element types name-free, parameters in scope, data types at their arity) is not modelled, with one exception: (all) has the premise that the element type of its destination is name-free (`Typed.all`). R-ALL-DONE, R-TAB-ALL and R-GPU-ALL type the collected set by (set), which asks for it (`typed_set_dest`). In the specification it follows from `Γ;Δ ⊢ d : set(τ)` and the well-formedness of the types in contexts | `Typing`, `PresAux` | Convention (§1.9; every type in a context is well-formed) |
| §2.7 (determined instances, ascriptions, the convention for literals) is not modelled; typing asks for *some* instance, as §2.2–§2.5 do, and ascriptions are removed before §3 (§1.3) | — | States (§2.7 is a requirement on the checker, not part of §3 and §4) |
| `Δ ⊢ S` of v0.10.1 is `WTC`: `WTW` (the definition of v0.10 without closedness), every type in `Δ` closed, and every task typed with closed types (`TaskClosed`: closed `Π`, closed written types `Proc.TClosed`, and some all-`ᵘ` context of closed types that types the process). The instances recorded at calls count as written types (§1.9: "a use in `P₀` or in a state has a closed instance"). `WT` without any closedness is kept: Theorem 1 holds for it (`theorem1'`), and `theorem1_closed` is derived from it with Lemma 10(a) | `ConfigTyping`, `Closed` | States (§4.1, item 1, with E1) |
| Search statuses have no closedness condition in `WTC`; their goals are closed by `WTC.search_closed`, given `PredVariantsClosed`. The contexts under which search branches are typed are not shown to be closed (`WellModed` takes some all-`ᵘ` context), and `Realized` does not ask for a closed context: a realized query of v0.10.1 (§3.4, closed `Γ'`) is realized in the sense of `Realized`, so the statements about `Realized` cover it. For R26 the branch of the variant at the closed instance is checked directly | `Closed`, `ConfigTyping`, `RegressionTP` | States (§3.4 and §4.1 of v0.10.1; §4 "Type parameters") |
| `Program.Ok` asks that the variants for a `Ref` be well-typed at the instance of the signature at that `Ref` (`pureOk`, `procOk`). Lemma 10(a) derives this for variants `Bσ` of a clause that is well-typed with its parameters (`PureClauseOk.inst`, `ProcClauseOk.inst`); it is not derived for `Program` in general, because variants are a parameter of `Program` | `ConfigTyping`, `Instantiate` | States (§4 "Type parameters", by Lemma 10(a)) |
| `VariantsClosed P` (procedure variants at closed instances have closed written types), `PredVariantsClosed P` (the same for predicate variants) and `VariantsUniform P` (the variants of a predicate at two instances differ only in written types and instances; since 0.2.44 also the outcomes of S-NOT and S-AGG are the same at every instance, as the traversals they stand for are) are hypotheses for the same reason. They hold for variants of the form `Bσ`, `Gσ` (`Proc.tsubst_TClosed`, `Goal.tsubst_TClosed`, `Goal.erase_tsubst`); the fixture satisfies the last two (`FxT.pt_variantsClosed`, `FxT.pt_uniform`) | `Closed`, `Observe` | States (§1.7 of v0.10.1, Lemma 10(b), (d)) |
| Lemma 10(c): the dependency graph is data (`DepGraph`), since the declarations of the development are maps without a program text from which uses could be read; that it is the graph of the program (its uses those of the clauses and data declarations) is not formulated. The starting pairs are a finite list `I₀`: the admissible typing of `P₀` (§2.7), the tables and `Ext` that supply them are not modelled. Groups are the sets of declarations that reach each other; the acyclic order of the groups is not built but replaced by the number of reachable declarations. An instance substitution is identified by its values on the parameters of its declaration, which is all that a use reads (`DepGraph.WF.over`) | `Instances` | States (§1.9, §2.7; the sketch of Lemma 10(c)) |
| `bulkTyped`: tables and GPU-eligible predicates have closed signatures, so the instance at a call is the signature; the hypothesis is stated for the instance at the call. Since 2026-12-15 it is a theorem where `bulkExt` is `ext(p)` (`bulkTyped_of_ext`) | `ConfigTyping`, `Bulk` | States (§1.9, §3.6) |
| `Eligible P cls p` is GPU eligibility as §3.6 states it, on the clauses as written: every predicate reachable from `p` is declared with outputs only, at closed types; every term of a reachable clause is a variable or a constant (`.const`; no constructor, no set value); every built-in called there is a test (all its positions inputs). The static layer's `Decls.gpuEligible` stays abstract; that it implies `Eligible` is not stated | `LeastModel` | States (§3.6) |
| A clause instance has the arity of its clause (`Derives.call` asks `c.1.length = ū.length`), so the model holds atoms of the declared arity only | `LeastModel` | States (§3.4) |
| The model is typed "by some closed instance of its signature" (§3.4). `ModelAt` derives at the instance of the call, `Model` at some instance substitution (`InstSubst`), open parameters allowed; a derivation at an instance with open parameters gives one at a closed instance by Lemma 10(a), which is not mechanized. Soundness is stated at the instance of a realized query, which is closed in a well-typed state (Lemma 10(b)) | `LeastModel`, `Theorem5` | States (§3.4, §1.9) |

### Negated calls and aggregates (v0.12)

| Reading or hypothesis | Where | Specification |
| --- | --- | --- |
| The outcome of a sub-search is a parameter of the program (`negates`, `collects`), as the completions of a built-in are; S-NOT and S-AGG read it with the instance erased and, for an aggregate, at the atom with its tuple variables numbered (`canonAtom`) | `Dynamic` | States the rules level by level (§3.4); that the parameters are the traversals of the levels below is the hypothesis of the next row, to be discharged |
| `Program.SubSearchOk Δ`: at every well-typed negated call with ground arguments, an answer means the traversal of `q(v̄)` yields one, an exhausted outcome that it ends without one, an infinite one that it never ends and yields nothing; at every well-typed aggregate at a node, an exhausted outcome means the traversal of its atom ends with answers whose tuples are those listed, an infinite one that it never ends. It is what S-NOT and S-AGG say, read as a hypothesis because the outcomes are parameters of `Program`; the theorems use the answer and exhausted parts. That outcomes satisfying it exist (the rules are well-defined level by level) is proved: `Program.leveled_subSearchOk` (`Outcomes`, 0.2.47) | `Theorem5Levels` | States (§3.4, S-NOT, S-AGG); satisfied by `Program.leveled` |
| `Program.OutcomesAgree Δ M`: where the rules read an outcome, at a well-typed negated call with ground arguments and at a well-typed aggregate whose atom has no variable outside its tuple, an answer puts the atom in `M`, an exhausted traversal keeps it out, and an exhausted aggregate lists exactly the tuples of `M`; an infinite traversal says nothing. A hypothesis of Theorem 5(a) and (b) for the perfect model in `Theorem5Perfect`; R32's fixture satisfies it. **Proved** from `Program.SubSearchOk` by induction on the levels (`outcomesAgree_perfect`), the aggregate case with the premises of (p-agg) that its tuple variables are new and made ground by the query | `Perfect`, `Theorem5Perfect`, `Theorem5Levels` | States the argument: "it uses (a) and (b) for the levels below" (§4.3) |
| `Program.AggValues`: `agg(S)` is a value of `res(agg, τ̄)` in the world of its tuples (`count` and `sum` give numbers, `min` and `max` an element of a name-free type). A hypothesis on the parameter `aggregate` of Theorem 5(f) and Lemma 7(b) of v0.12 | `World12` | States (§3.4, §2.4 `res`) |
| The extension of §3.6, taken per component of the relation instances with the witnesses "values of their types that contain no name", is read as the perfect model of the empty world (`PerfectModel P cls NCtx.empty ℓ`): the same witnesses (a value typed in the empty world has no name, `HasTy.names_nil`), built by levels rather than by components (§3.6: the two orders agree), with relation instances as atoms whose relation positions hold set values | `World12` | States the definition per component; reading |
| `bulkExt q` of v0.12 (`hext` of `Theorem4v12`): a row of the column types made of values without names (`TyL` in the empty world) is in `bulkExt q` iff it is in the perfect model of the empty world at `q`. With `Program.Ok.bulkTyped` this is `ext(q)` of §3.6 read by levels; the instance `q` is that of the call, which is irrelevant for predicates without type parameters (§3.6 asks for closed signatures) | `Theorem4v12` | Reading of the bulk engine |
| The inputs of a bulk query are values without names (`InpVW … NCtx.empty`): the relation arguments of an eligible predicate are sets over row types, which contain no name | `Theorem4v12` | States §3.6 for the query |
| `Program.AggSet`: `agg(S)` depends on the members of `S` only, not on the order or repetition in which a traversal lists them | `Perfect` | States (`agg(S)` of a set `S`, §3.4) |
| A negated call and an aggregate are read at the instance of their call: S-NOT and S-AGG read the outcome at `q` with its instance, and the perfect model holds atoms at an instance (`ModelAt`); the outcome is the same at every instance (`VariantsUniform`) | `Dynamic`, `Perfect`, `Observe` | §3.4 names "the traversal of `q(v̄)`", the call as it stands; atoms of the model are typed "by some closed instance" |
| The atoms of the perfect model are untyped, as those of `Model`; so is the set `S` of an aggregate, the tuples of terms `w̄` of its length at which the atom holds, where §3.4 takes values of the types `τ̄`. The two agree where the tuples of the model are values of their types, as the answers of a traversal are (Lemma 5(e2)); that every tuple of the model is one is not mechanized | `Perfect` (`Program.TupleIn`) | Silent on untyped atoms; values of `τ̄` stated |
| Levels are any stratification `ℓ` (`Stratified cls ℓ`), not necessarily the least numbers of §1.6; the theorems hold for each. A table's row clauses have no calls; a built-in is below every level (`PredSym.Below`) | `Perfect` | States the least levels; one exists iff the program is stratified (§1.6) |
| A divergent node is a branch whose goal is a negated call or an aggregate with an infinite outcome (`Program.Divergent`); that its one child is itself is `Program.Divergent.self` | `Perfect` | States (§3.4) |

## Findings and remarks against the specification

All other readings above are, in my judgment, not gaps in a statement of the
specification: the specification states the condition, or it follows from a
convention that it declares.

**Erratum E1 (found here as finding 1; corrected in v0.10.1).** §4.1, `Δ ⊢ S`,
with Theorem 1. v0.10 added "every type in `Δ` is closed" to `Δ ⊢ S`, and
nothing about the types written in the processes of tasks. With that
definition Theorem 1 fails for a well-typed state.
Counterexample: `Φ = M = ∅`, `Δ = ∅` (no `Ext`), one task
`⟨(νc:⋄α,1) c(y) . (∃x:⋄α) (x = y) . 0, run⟩`, typed under `Γ = ∅`, `Π = ∅`
by (newc) at `⋄α`, (recv) with `y : ⋄α`, (exists) and (unify) at `⋄α`. So
`∅ ⊢ S`. R-NEWC allocates `c`; every `Δ'` with `Δ' ⊢ S'` has `c ∈ dom Δ'`
and `Δ'(c) = ch(τ)` with `τ` closed, (recv) gives `y : τ`, and (unify) asks
`⋄α = τ`, which no closed `τ` satisfies. No execution of a program reaches
such a state (§1.9: the types written in `P₀` are closed; a variant at a
closed instance has closed types), but Theorem 1 ranges over all well-typed
states. The "Type parameters" paragraph of §4 says "a state … contain[s]
closed types only (§4.1)", and §1.9 says it for `P₀` and for the instances
of uses in a state; §4.1 should also ask that the types written in the
processes of tasks be closed. v0.10.1 does so (§4.1, item 1; §1.7; §3.4;
Lemma 10(b); R30; Appendix A, item 9). The mechanization proves Theorem 1
for the corrected definition (`theorem1_closed`, with `WTC`) and for the
definition without any closedness (`theorem1'`), and checks the
counterexample as R30.

**Remark 1 (§4 "Type parameters", Lemma 10(d), first sentence).** Theorem 1
holds only for the variant at the instance at which the call is typed, and
that instance is not part of the state. Example: `proc q : +α`,
`q(y) :- (∃h:α) (h = y) . 0`, and the task `q(1) . 0`, typed at `α ↦ int`.
R-PROC with the variant at `α ↦ string` gives `(∃h:string) (h = 1) . 0`,
which is not typed. The specification says so ("a variant of that
instance"), so this is not a gap in a statement; but "the transitions of a
state are determined by the state alone" holds for the erasure of the
written types only: the written types of the result depend on the typing.
The mechanization makes the instance part of the call (`Ref`).

## Open

`StreamLog/Open.lean`, not imported by the root, holds no statement at
present. The two that stood there are proved: `mguTyped : MguTyped D`
(`Unify`) and `mguExists : MguExists` (`SearchProgress`, from `exists_mgu`
in `Unify`). The transfer of type preservation to an arbitrary `IsMgu` does
not need uniqueness of mgus up to renaming (see the `MguTyped` row above).

Lemma 5(e2) at its final instances and Lemma 5(e3) are proved since
2026-12-13 (`Witness`), (e3) as the soundness of a successful path (see
"Dynamic layer" for the reading). Lemma 8 is complete
since 2026-12-13 (`Traverse`), and so is Lemma 6(c) (`Levels`). The ordered
search tree they need is there since 2026-12-11 (`Tree`): nodes by their
paths, unique up to variants, every configuration of the traversal a prefix of
the tree with its answers in left-to-right order (Lemma 8 (I2), (I3)), and the
traversal a function of the query (Lemma 6(c)). Under it: renamings that
rename binders too (`Goal.subst_ren`), mgus and the traversal equivariant
under them (`IsMgu.ren`, `Trav.ren`), mgus unique up to renaming
(`IsMgu.variant`), and Lemma 6(a), (b) (`Determinism`).

Lemma 10(c) and R28 are proved since 2026-12-13 (`Instances`), for the
dependency graph given as data (see "Type parameters"). Lemma 10(d) is proved for the pure search and the
reference traversal (`Observe`) and, since 2026-12-13, for every rule of
§3.3 to §3.6 and for finite executions (`ObserveProc`).

With these, every fact, lemma and theorem of §4 in the scope of Stage 1-L is
proved, with the hypotheses and readings stated above. Corollary 1.1 and
Theorems 2–5 are outside it: they are about `ext(p)`, devices and the
runtime, and the ROADMAP places them with the bulk and process layers.

The bulk layer (ROADMAP 0.3) started on 2026-12-15 with Lemma 7 (`Bulk`), on
a least model defined from the clauses as written (`LeastModel`),
Theorem 5(a), soundness (`Theorem5`), and Theorem 5(b), completeness by
lifting a ground proof to a path of the search tree (`Completeness`). Since
`0.2.19` Theorem 5 is complete: the infinite case of (c) (`Leftmost`), (d) and
(e) at the level of tasks (`Consumers`) and (f) (`Theorem5Tree`). Next are
Since `0.2.20` Theorem 4 is complete too: 4(a) over states (`Theorem4`), 4(b) as a weak
bisimulation with the same traces, and 4(c) (`Theorem4Bisim`), and since `0.2.21` with the
outcome labels `✓` and `δ` in 4(b)'s trace equivalence. Theorem 5 on the search tree itself and its
finite case of (c) are there since `0.2.7` (`Theorem5Tree`), and Theorem
4(a) at the level of the task (`Theorem4`), and since `0.2.8` Theorem 4(b) at
the level of results (`Theorem4b`). Theorem 4 (transparency by construction; agreement with a terminating
depth-first `all` from Theorem 5 and Lemma 7). The register of deferred
items of the project lists what the mechanization still leaves out.
