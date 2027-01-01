# Notes on part 2

Places are sections of `../spec.md`. "No effect" means: no trace depends on the reading.

## A. Places that are open or contradict each other

**A1. §3.3, the rules against the text on doomed tasks.** The rules in the box have no premise "the task is not doomed". Read alone, a doomed task at `0` could take R-END, one at a send R-SEND, and so on. The text under *Groups* says that no rule applies to a doomed task except R-WAKE and then R-KILL. I follow the text: `own_steps` offers a doomed task these two only, and the environment does not serve it (R-IN, R-ON-IN). With the other reading a member could still send after the first failure. **No file in `cases/` tells the two readings apart**: I ran them all with both, and every trace is the same, B44 included. A program that does: a group whose first member spawns two tasks `out⟨n⟩ . (0 = 1) . 0`; only the other reading shows `caught(fail) out!2`. The premise belongs in the box.

**A2. §3.1, used identities.** The bullets for `U` say that R-PAR and R-SPAWN add new identities and that *every other rule leaves `U` unchanged*. R-GROUP makes a task as well, and the list above it says that R-GROUP is like R-SPAWN for identities. Literally, an identity made by R-GROUP is not in `U` although `U` must contain the identity of every task. "Equivalently, … no identity introduced by R-PAR or R-SPAWN" and *Task population* ("R-PAR and R-SPAWN each add one task") omit R-GROUP too. I treat R-GROUP like R-SPAWN. No effect.

**A3. §1.2, the written form of strings and sets.** §1.2 defines the written form for `rat`, `int` and data types and says that no other type has a second form. It does not say how a string or a set is written. I take both from the traces of §5.1: `{"B","Z"}`, elements ascending, commas without blanks. How a quotation mark, a backslash or a line break inside a string is written is said nowhere. Possible: raw, or escaped. Raw is ambiguous (`{"a","b"}` could be one string or two), and §1.2 wants the written form to be unique, so I write `\"`, `\\`, `\n`, `\r`, `\t`; every other character stands for itself. This is a guess. "Without blanks" (TASK.md) I read as being about the notation: a blank that belongs to a string stays.

**A4. §3.3, a send on an abandoned channel that is not plainly abandoned.** R-SEND and R-SEND-GONE both apply, and both are traces. §4.5 (R39) says so as well, and §5 allows both. No file in `cases/` has such a channel: a machine that never lets R-SEND apply on an abandoned channel passes all of them. R39 would be worth a case of its own.

**A5. §3.3 with §3.1, a send whose message holds the last receive end of its own channel** (`c⁺⟨c⁻⟩ . out⟨0⟩ . 0`). The premises are read in the state before the step. There the process still holds `c⁻`, so the channel is not abandoned, R-SEND is the only rule, and settling then drops the message. Trace: `out!0 ✓`, and no `err(closed)`. One could think that the send is "to nobody"; the text does not support it. A second send would fail.

**A6. §3.3, R-ERROR: which names count for the mark.** `fn(P)` is taken of the process as it stands before the failing step, the failing action included. So a failing task that holds `c⁺` only in the action that fails still marks `c`. The same for `fwc(P)`: the capabilities of a send that fails are poisoned (the text says this one explicitly).

**A7. §3.10 is out of date.** "Channel names can be sent, write capabilities cannot" contradicts §1.2 and §2.5 of this version. "Telling the two apart … needs channel closing (§6, item 2). Until then a server must be stopped by a message" describes closing as future, and §6 item 2 is now about something else. The trace claimed there (`out!7 out!7 δ`) is right, because that server uses its channel through one name. No effect.

**A8. §3.2, R-IN and the values of the list.** R-IN has the premise that the value has the type of the channel. The task does not say what happens with a value in the list that has not. I let R-IN fail, so the input is skipped like one that nobody receives. By §1.2 `4/2` is no input at `int`, and `007` none at all.

**A9. Infinite runs.** They are excluded by the task. If one comes up all the same, it gives no trace, since a trace belongs to a run that ends or waits. So a program with infinite runs only prints `[]` if its states recur, and `null` if they do not.

**A10. The introduction's first paragraph** lacks full stops between the sentences on v0.13.4 to v0.13.7. No effect.

## B. Instructions that were unclear

- **The form of an input's value.** Every file in `cases/` has an empty `inputs`, and neither FORMAT.md nor TASK.md says what `value` looks like. I accept a term of the neutral form (`{"term":"int","value":"7"}`) and also a text in the written form (`"7"`, `"cons(1,nil)"`) or a JSON number.
- **The term `tuple`** is named in FORMAT.md without its fields, and §1.3 has no such term. None occurs in any file. I accept `elements` or `args`; nothing tests it.
- **S1 to S5** come without inputs, so what §5.2 requires of them cannot be seen in these files: they show only the events before the first input. I tested S1 and S3 with their inputs separately. S2, S4 and S5 I ran without inputs only.
- **The bound of 1,500 states** does not say whether each search step counts as a state. It matters only for speed here (C2).
- **The files are already normalized.** The rows of `item` come as 1, 2 and those of `word` as B, Z, a, whereas §5.1 and §5.3 want them loaded in another order; `{1/2, 1/3, 0, 2/4}` comes with three elements; `{3, 1, 2}` comes sorted; `4/2` in B27 comes as the integer 2. So B2, B8, B18, B19, B26, B27 and G21 cannot catch here the faults they were made for. The machine sorts rows and sets, removes duplicates and reduces fractions itself.

## C. How the machine goes about it

**C1. One function for each rule.** S-NOT and S-AGG run the reference traversal of the inner query inside one step, as the rules say. Settling (§3.1) is part of every transition. `reach`, closed, abandoned and plainly abandoned are computed from the state by their definitions.

**C2. Two explorations.** The first takes every step of every task in every order, each single search step included. Only if it has not finished after 28 seconds does a second one start. That one takes at once those steps of a task that touch nothing but the task and leave `fn(P)` and `fwc(P)` as they are (R-EXISTS, R-UNIFY, R-PROC, the search steps, the bulk queries that succeed, …). Argument: such a step stays enabled until it is taken or the task is killed; it commutes with every step of every other task, because others see a task only through the names it holds; and R-KILL leaves the same behind before and after it. This is a shortcut for speed, and the task asks for none; it is never used for a program that the first exploration finishes, and none of the 135 cases needs it (the largest has 190 states).

**C3. States up to names.** Two states are merged only if their complete descriptions are equal after numbering the channels, futures and groups. The numbering is found by refinement and may miss a symmetry; then a state is explored twice, and no trace changes.

**C4. Bulk queries** are evaluated by components with naive iteration of `T_C`, and not by the search.

## D. What was tested

- The 135 cases: 127 show exactly the trace of the tables in §5.1 and §5.3. The 3 files `G11-c-…` show `report!{} ✓`, as the note under the table of §5.1 says. The 5 S files show the events of §5.2 before the first input.
- 42 further programs with traces derived by hand from the rules (groups inside groups, killed holders, ends in messages and in futures, marks, several receivers of one input, skipped inputs). All agree.
- 2,789 random process programs: both explorations, and the first one without merging states up to names, gave the same traces. 11 more were not compared, because they ran into the time limit of the test (8 seconds). For some of the largest the run without merging did not finish, and only the other two were compared. In every state of the first exploration the state was settled and each unresolved future had exactly one owner (§4.1).
- 3,000 random flat predicates without recursion: `all`, `tabled all` and `@gpu all` agree (Theorem 4(b)). 300 random relations: recursion through a relation argument gives the transitive closure.
- All of these tests are mine, as is the machine. They show that it is consistent, and not that I read the text rightly.
