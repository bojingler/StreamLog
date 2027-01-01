# Who may do what, and why: models of OpenFGA

[OpenFGA](https://openfga.dev) answers "may this user do that?" from an authorization model, with groups in groups, folders in folders and exceptions, and from tuples such as "anne is a member of the board". This program reads the same models and tuples from their files, answers the same question, and two things more: who can, and what can somebody; and it says **why**, or what is missing.

It is made for the files beside an OpenFGA server: to look into a model while it is written, to run its tests, to explain a decision. It doesn't replace the server: it has no store that changes, no interface of OpenFGA's own, and no conditions.

**State**: a first version. Its tests compare the answers on random models with a second evaluator of our own, which was written after OpenFGA's documents. Of the 54 [sample stores](https://github.com/openfga/sample-stores) that OpenFGA publishes (commit `6802b4d`) it reads 36, and gives the expected answer in all 1,745 tests that they hold. It refuses the other 18, as it should: 14 have conditions, and 4 modules. It has not been run beside a real OpenFGA server, and nobody uses it yet.

## Try it

From the root of the repository:

```sh
cargo build --release -p streamlog-fga
cd apps/openfga/example
alias fga=../../../target/release/streamlog-fga
```

[`files.fga.yaml`](example/files.fga.yaml) has a model for the files of a small company, a dozen tuples, and tests. Why may Anne see the folder with the plans?

```text
$ fga why files.fga.yaml user:anne viewer folder:plans
yes: user:anne has `viewer` on folder:plans
  user:anne has `member` on group:board (files.fga.yaml:41)
  everybody with `member` on group:board has `member` on group:staff (files.fga.yaml:42)
  so user:anne has `member` on group:staff, as one of group:board#member
  everybody with `member` on group:staff has `viewer` on folder:company (files.fga.yaml:45)
  so user:anne has `viewer` on folder:company, as one of group:staff#member
  folder:company is a `parent` of folder:plans (files.fga.yaml:46)
  so user:anne has `viewer` on folder:plans: the definition (files.fga.yaml:21) gives it to whoever has `viewer` on its `parent`
  there is no other reason
```

And why may Bob not sign the budget, in spite of being one of its signers?

```text
$ fga why files.fga.yaml user:bob can_sign document:budget
no: user:bob does not have `can_sign` on document:budget
  `can_sign` on document:budget (defined as `signer and viewer`, files.fga.yaml:32):
    all of this is needed: `signer and viewer`
      `signer` is fulfilled
      user:bob does not have `viewer` on document:budget (defined as `([user, user:*, group#member] or editor or viewer from parent) but not blocked`, files.fga.yaml:29):
        `[user, user:*, group#member] or editor or viewer from parent` is fulfilled, but `blocked` takes it away:
          user:bob has `blocked` on document:budget (files.fga.yaml:49)
```

| Command | Answers |
| --- | --- |
| `check <store> <user> <relation> <object>` | may this user? `yes` or `no` |
| `why <store> <user> <relation> <object>` | the same with the reason: one with the fewest tuples, and whether there are others; or everything that is missing |
| `who <store> <relation> <object> [<type>]` | who can? `user:*` stands for everybody and is not counted out; with `group#member` the groups |
| `what <store> <user> <relation> <type>` | to which objects of this type? |
| `test <store>...` | the tests in the files, `check`, `list_objects` and `list_users`, as `fga model test` runs them, with a line for each difference |
| `rules <store>` | the model as a program of StreamLog |
| `serve <store>` | the service below |

The status is 0 for yes, 1 for no or for tests that fail, and 2 if there is no answer: a file with a mistake, or a relation that the model doesn't have.

## What it reads

- **The model**, in `*.fga` or in the store file: the schemas 1.1 and 1.2 with types, relations, `[user, user:*, group#member]`, `or`, `and`, `but not`, parentheses, `viewer from parent`, and comments. It refuses what OpenFGA refuses, such as a relation that nobody can ever have.
- **The store**, `*.fga.yaml`: `model` or `model_file`, `tuples`, `tuple_file` and `tuple_files` (YAML, JSON, CSV), and `tests`. Files outside of its folder are read only with `--allow-external-files`. Of YAML it knows what these files use, and refuses the rest with its line: anchors, tags, a text that goes over several lines without `|`, a key that is there twice.

## What it does not support, or does otherwise

| | |
| --- | --- |
| Conditions (`user with …`, `condition`), modules (`fga.mod`, `extend`), models in JSON | refused, with the line |
| A relation that depends on its own absence, by a `but not` that leads back to it over other objects | refused, with the way it goes. OpenFGA takes such a model today and answers no where it comes back to where it was. That is fine until the tuples go in a circle; then the answer depends on where one begins. It has [announced](https://openfga.dev/blog/weighted-graph-upcoming-changes) that it will refuse models of this kind |
| A set as the user, `check group:board#member …` | answered as OpenFGA's server has done it so far: the set has what the tuples give to it, and the relation by which it is one. With its new algorithm, which has to be switched on today, OpenFGA answers some of these questions otherwise |
| `user:*` as the user of a relation with `but not` | yes, if nothing takes it from everybody. OpenFGA's new algorithm gives an error |
| Limits | none for the steps to an answer (OpenFGA: 25) or for the length of a list (OpenFGA: 1000); an answer that takes longer than 30 seconds is an error |
| A colon in the name of an object, `place:https://example.org/` | is taken; OpenFGA refuses it |
| A change of the tuples while the service runs | counts after a restart |

## As a service, and as a plug-in of the gate

```sh
cargo run --release -p streamlog-fga -- serve apps/openfga/example/files.fga.yaml
```

It answers the [Authorization API 1.0](https://openid.net/specs/authorization-api-1_0.html) of the OpenID Foundation (AuthZEN) at `POST /access/v1/evaluation` on `127.0.0.1:7071`. The subject is the user, the name of the action the relation, and the resource the object, as [OpenFGA maps them](https://openfga.dev/docs/interacting/authzen):

```json
{"subject":{"type":"user","id":"bob"},"action":{"name":"viewer"},"resource":{"type":"document","id":"budget"}}
```

The answer is `{"decision":false,"context":{"reason":"…","because":["…"]}}` with the lines of `why`. They name groups and other users' tuples. If whoever asks must not see that, start it with `--no-reasons`. A question that the model doesn't know gets the status 400, not a no. With `FGA_TOKEN` set a request has to bring `Authorization: Bearer …`. Of the standard it has this one question: no lists of questions, no search, no metadata. The standard demands a secured connection, and there is no TLS here: keep it on your own machine or network, or put a program before it that adds TLS.

[The gate for agents](../gate/README.md) can ask it who may do what:

```sh
cargo run --release -p streamlog-gate -- --policy apps/gate/policy --authorize http://127.0.0.1:7071
```

The gate asks about the type `agent`, the relations `reads`, `writes`, `sends` and `may_send`, and the type `place`, so the model has to have those that your agents use. The example has the first two, and the gate refuses a call for which it gets no answer.

**In a container**: `docker compose -f apps/openfga/compose.yaml up --detach`. It holds one program and reads your folder without being able to change it. To let a gate in a container ask it, put both in one network and give the gate `--authorize http://fga:7071`.

## How it works

Each relation of the model becomes a predicate, `or` several clauses, `and` a conjunction, `but not` a negated call, and `viewer from parent` a recursion over the tuples:

```text
can_folder_viewer(T, O, K) :- can_folder_owner(T, O, K).
can_folder_viewer(T, O, K) :- member(up("folder#parent", O, "folder", P), T), can_folder_viewer(T, P, K).
```

`T` are the tuples, and not all of them. The program begins at the object, or for `what` at the user, asks for the tuples there, sees from the model and from what it got where to look next, and decides when nothing more is missing. So the time for a question depends on what has to do with it, not on the number of tuples in the store. Circles in the data, two groups that are in each other, need no care: `tabled all` ends on them. [`frame.kl1`](src/frame.kl1) has that part, and `fga rules files.fga.yaml` prints the whole program.

The reasons are put together from what the rules have found. If the rules say yes and no chain of tuples leads there, one of both is wrong, and the program says that instead of an answer.
