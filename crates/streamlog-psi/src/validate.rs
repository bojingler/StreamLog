//! Configuration typing `Δ ⊢ S` (specification §4.1), checked on concrete states.
//!
//! The validator decides the witnessed form of the definition: a search status is compared
//! with the traversal configuration it carries, never with a configuration it would have
//! to search for (§4.5, R19).

use crate::machine::{Machine, State, Status, Task};
use crate::search::stack_variant;
use std::collections::{BTreeMap, BTreeSet};
use streamlog_check::{Caps, Checker, Delta, Gamma, Obligations};
use streamlog_core::{Action, AllKind, Cap, FutState, Name, Proc, Query, Term, Ty};

/// The query form at the head of a process: its query and, for `all`, its template.
fn search_form(p: &Proc) -> Option<(&Query, Option<&Term>)> {
    match p {
        Proc::If(q, _, _) => Some((q, None)),
        Proc::Act(Action::Once(q), _) => Some((q, None)),
        // `tabled all` and `@gpu all` have no search state.
        Proc::Act(Action::All(AllKind::Dfs, _, t, q), _) => Some((q, Some(t))),
        _ => None,
    }
}

fn value(checker: &Checker<'_>, delta: &Delta, v: &Term, ty: &Ty) -> Result<(), String> {
    if !v.is_ground() {
        return Err(format!("`{v}` is not a value"));
    }
    checker.check(&Gamma::new(), delta, v, ty)
}

/// A task is typed under `Δ` with promise context `Π`; returns `Π`.
pub fn task_typed(machine: &Machine<'_>, s: &State, task: &Task) -> Result<Caps, String> {
    let checker = Checker::new(machine.prog);

    // 1. Process: ∅;Γ;Δ;Π ⊢ P for a Γ that maps every variable of P to a ᵘ type, where every
    //    type is closed: those of Γ and Π, and every type written in P (v0.10.1, E1; R30).
    let mut gamma = Gamma::new();
    for x in task.proc.free_vars() {
        let ty = task.var_types.get(&x).ok_or_else(|| format!("the variable `{x}` has no recorded type"))?;
        if !ty.is_closed() {
            return Err(format!("the variable `{x}` has the type {ty}, which is not closed (§4.1)"));
        }
        gamma.insert(x, (ty.clone(), false));
    }
    let mut written = Vec::new();
    streamlog_check::types_in_proc(&task.proc, &mut written);
    if let Some(ty) = written.iter().find(|t| !t.is_closed()) {
        return Err(format!(
            "the type {ty} written in the process of the task is not closed: a process with a type parameter in a binder is the body of a clause, not the process of a task (§4.1, R30)"
        ));
    }
    let caps = checker.proc(&Obligations::new(), &gamma, &s.world, &BTreeMap::new(), &task.proc)?;
    if let Some(c) = caps.keys().find(|c| matches!(c, Cap::Var(_))) {
        return Err(format!(
            "the task uses the promise variable `{}`, which no context provides",
            streamlog_check::cap_name(c)
        ));
    }
    // The capabilities a typed process uses are the ones it mentions (Lemma 9).
    let mentioned: BTreeSet<Cap> = task.proc.fwc().into_iter().map(Cap::Fut).collect();
    if mentioned != caps.keys().cloned().collect() {
        return Err("fwc(P) differs from the domain of the inferred Π".into());
    }

    // 2. Status coherence.
    match (&task.status, &task.proc) {
        (Status::Run, _) => {}
        (Status::WaitF(f), Proc::Act(Action::Wait(Term::Name(g), _), _)) if f == g => {}
        (Status::WaitC(c), Proc::Act(Action::Recv(Term::Name(d) | Term::End(d, _), ..), _))
            if c == d && s.mailboxes.contains_key(c) => {}
        (Status::WaitC(c), Proc::On(Term::Name(d) | Term::End(d, _), ..))
            if c == d && s.mailboxes.contains_key(c) => {}
        (Status::Blk(c), Proc::Act(Action::Send(Term::Name(d) | Term::End(d, _), ..), _))
            if c == d && s.mailboxes.contains_key(c) => {}
        (Status::Srch(..), p) if search_form(p).is_some() => {}
        (status, p) => return Err(format!("the status {status:?} does not match the head of `{p}`")),
    }

    // 3. Search invariant, in its witnessed form.
    match (&task.status, &task.witness) {
        (Status::Srch(stack, answers), Some(witness)) => {
            let (query, template) = search_form(&task.proc).expect("checked above");
            if &witness.query != query {
                return Err("the traversal witness belongs to another query".into());
            }
            if !stack_variant(stack, &witness.stack) {
                return Err("the search stack is not the stack of its traversal witness (up to ≐)".into());
            }
            // What §4.1 derives instead of requiring it: the traversal takes its variants at
            // closed instances (§1.7), so every type written in a goal of Ξ is closed.
            let mut written = Vec::new();
            for branch in stack {
                streamlog_check::types_in_goal(&branch.goal, &mut written);
            }
            if let Some(ty) = written.iter().find(|t| !t.is_closed()) {
                return Err(format!(
                    "the type {ty} written in a goal of the search is not closed: S-CALL takes its variants at closed instances (§1.7, §4.1)"
                ));
            }
            match template {
                Some(t) => {
                    if answers != &witness.collected(t) {
                        return Err(
                            "the collected answers are not the projections of the answers yielded so far"
                                .into(),
                        );
                    }
                }
                None => {
                    if !witness.yielded.is_empty() || !answers.is_empty() {
                        return Err("a `once` or `if` search has yielded or collected an answer".into());
                    }
                }
            }
        }
        (Status::Srch(..), None) => {
            return Err("a search status without a traversal witness cannot be validated (R19, R21)".into());
        }
        (_, Some(_)) => return Err("a traversal witness outside a search status".into()),
        (_, None) => {}
    }
    Ok(caps)
}

/// `Δ ⊢ S` for `Δ = s.world`.
pub fn validate(machine: &Machine<'_>, s: &State) -> Result<(), String> {
    let prog = machine.prog;
    let checker = Checker::new(prog);
    let delta = &s.world;

    // Every type in Δ is closed (§4.1).
    if let Some((name, ty)) = delta.iter().find(|(_, t)| !t.is_closed()) {
        return Err(format!("`{name}` has the type {ty} in Δ, which is not closed (§4.1)"));
    }

    // dom Δ = dom Φ ∪ dom M ∪ Ext, dom M ∩ Ext = ∅, and Δ agrees with Δ₀ on Ext.
    let delta0 = prog.delta0();
    for (c, ty) in &delta0 {
        if delta.get(c) != Some(ty) {
            return Err(format!("Δ does not agree with Δ₀ on `{c}`"));
        }
    }
    for name in delta.keys() {
        let known =
            s.futures.contains_key(name) || s.mailboxes.contains_key(name) || delta0.contains_key(name);
        if !known {
            return Err(format!("`{name}` is in Δ but is neither allocated nor an environment channel"));
        }
        if name.is_ext() && !delta0.contains_key(name) {
            return Err(format!("`{name}` is not a declared environment channel"));
        }
    }
    if let Some(c) = s.mailboxes.keys().find(|c| c.is_ext()) {
        return Err(format!("the environment channel `{c}` has a mailbox"));
    }

    // Δ ⊢ Φ.
    for (f, state) in &s.futures {
        let Some(Ty::Fut(payload)) = delta.get(f) else {
            return Err(format!("the future `{f}` has no type fut(τ) in Δ"));
        };
        if let FutState::Some(v) = state {
            value(&checker, delta, v, payload).map_err(|why| format!("Φ({f}): {why}"))?;
        }
    }

    // The owners of capabilities (§4.1, v0.13): the tasks, the messages in the queues, and
    // the groups. Each holds its capabilities at a payload type, and no two hold the same.
    let mut owner: BTreeMap<Name, (String, Ty)> = BTreeMap::new();
    let mut own = |f: &Name, who: String, ty: Ty| -> Result<(), String> {
        match owner.insert(f.clone(), (who.clone(), ty)) {
            Some((other, _)) => Err(format!("the capability `{f}!` is held by both {other} and {who}")),
            None => Ok(()),
        }
    };

    // Δ ⊢ M: c : ch(τ ; prom(σ₁),…,prom(σₙ)), |q| ≤ κ, and every message ⟨v ; φ₁!,…,φₙ!⟩ with
    // ·;Δ ⊢ v : τ, pairwise distinct φᵢ, φᵢ : fut(σᵢ) ∈ Δ.
    for (c, mailbox) in &s.mailboxes {
        let Some((streamlog_core::Ends::Both, msg_ty)) = delta.get(c).and_then(streamlog_core::Msg::of)
        else {
            return Err(format!("the channel `{c}` has no type ch(μ) in Δ"));
        };
        if mailbox.capacity < 1 || mailbox.queue.len() as u32 > mailbox.capacity {
            return Err(format!(
                "the mailbox of `{c}` holds {} values with capacity {}",
                mailbox.queue.len(),
                mailbox.capacity
            ));
        }
        for (i, m) in mailbox.queue.iter().enumerate() {
            value(&checker, delta, &m.value, &msg_ty.value).map_err(|why| format!("M({c}): {why}"))?;
            if m.caps.len() != msg_ty.caps.len() {
                return Err(format!(
                    "M({c}): a message carries {} capabilities, and the channel's messages carry {}",
                    m.caps.len(),
                    msg_ty.caps.len()
                ));
            }
            for (f, sigma) in m.caps.iter().zip(&msg_ty.caps) {
                if delta.get(f) != Some(&Ty::fut(sigma.clone())) {
                    return Err(format!(
                        "M({c}): the capability `{f}!` is not of a future of type fut({sigma})"
                    ));
                }
                own(f, format!("message {} of `{c}`", i + 1), sigma.clone())?;
            }
        }
    }

    // Every abandoned channel has an empty queue (v0.13.8, erratum E8). With `Δ ⊢ 𝔾`, which
    // leaves no group without a member, this says that a well-typed state is settled (§3.1).
    if s.mailboxes.values().any(|m| !m.queue.is_empty()) {
        let reach = crate::machine::reach(s);
        for (c, m) in &s.mailboxes {
            if !m.queue.is_empty() && crate::machine::abandoned(&reach, c) {
                return Err(format!(
                    "the channel `{c}` is abandoned and {} message(s) are in its queue: the state is not settled (§3.1, §4.1)",
                    m.queue.len()
                ));
            }
        }
    }

    // Δ ⊢ 𝔾: parents reach ⊤, every group has a member task or lies above one that has,
    // each group's future is a fut(std::outcome), every task's group exists, and every group
    // below a marked group is marked.
    let mut live = BTreeSet::new();
    for (id, task) in &s.tasks {
        if let Some(h) = &task.group {
            if !s.groups.contains_key(h) {
                return Err(format!("task {id} is in the group {h}, which does not exist"));
            }
            live.extend(crate::machine::ancestry(s, h));
        }
    }
    for (h, g) in &s.groups {
        let chain = crate::machine::ancestry(s, h);
        if chain.last().and_then(|top| s.groups.get(top)).is_some_and(|top| top.parent.is_some()) {
            return Err(format!("following the parents of the group {h} does not reach ⊤"));
        }
        if !live.contains(h) {
            return Err(format!("the group {h} has no member task and lies above none"));
        }
        if delta.get(&g.future) != Some(&Ty::fut(Ty::outcome())) {
            return Err(format!("the future `{}` of the group {h} is not a fut(std::outcome)", g.future));
        }
        if g.mark.is_none() && chain.iter().any(|a| s.groups.get(a).is_some_and(|ga| ga.mark.is_some())) {
            return Err(format!("the group {h} lies below a marked group and has no mark"));
        }
        own(&g.future, format!("the group {h}"), Ty::outcome())?;
    }

    // Every task is typed with some Πᵢ.
    for (id, task) in &s.tasks {
        let caps = task_typed(machine, s, task).map_err(|why| format!("task {id}: {why}"))?;
        for (cap, ty) in caps {
            let Cap::Fut(f) = cap else { unreachable!("checked by task_typed") };
            own(&f, format!("task {id}"), ty)?;
        }
    }

    // Ownership invariant: ⋃ Πᵢ = { φ! : prom(τ) | Φ(φ) = None and Δ(φ) = fut(τ) }.
    for (f, state) in &s.futures {
        let unresolved = matches!(state, FutState::None);
        match (unresolved, owner.get(f)) {
            (true, None) => return Err(format!("the unresolved future `{f}` has no owner")),
            (false, Some((who, _))) => {
                return Err(format!("{who} holds `{f}!`, but `{f}` is already resolved"));
            }
            (true, Some((who, held))) => {
                if delta.get(f) != Some(&Ty::fut(held.clone())) {
                    return Err(format!(
                        "{who} holds `{f}!` at prom({held}), which is not the payload type of `{f}` in Δ"
                    ));
                }
            }
            (false, None) => {}
        }
    }
    if let Some((f, (who, _))) = owner.iter().find(|(f, _)| !s.futures.contains_key(*f)) {
        return Err(format!("{who} holds `{f}!`, but `{f}` is not allocated"));
    }
    Ok(())
}
