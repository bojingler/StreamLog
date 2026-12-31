# Concrete syntax and host interface

The specification defines the abstract syntax of StreamLog (§1) and leaves two things open:
how a program is written in a file, and how the environment channels of a program are
connected to the outside. This document settles both for this implementation. It adds
nothing to the language: every construct below stands for a construct of §1, and the
specification remains the authority on what it means. Since Beta (`1.0.0-beta.1`) this document is
normative (*What is normative, and what is promised*, below).

There are two concrete syntaxes. Both are read into the same core program, and all
checking is done on the core.

| Syntax | Files | Purpose |
| --- | --- | --- |
| Formal | `.sl` | The notation of the specification, so its programs can be pasted as they stand |
| KL1-flavoured | `.kl1` | Sugar over the formal syntax, in the style of the Fifth Generation languages |

`streamlog fmt <file> --formal`, `--ascii` or `--kl1` prints a program in either syntax.
Both syntaxes also have a notation for arithmetic, comparisons and lists, which the checker
expands into calls of the built-ins (*Operators and lists* below); `fmt` keeps it, and
`fmt --expand` prints the expansion. A program may be written in several files, and may
include modules of a standard library (*Included files*, *The standard library*). `streamlog
query` asks a program pure queries and prints their answers (*Queries*).

## What is normative, and what is promised

**What this document defines.**

- The two concrete syntaxes: the characters and tokens of a program file, the two grammars,
  the notation for operators, lists, patterns and clause sets with its translation into the
  language of the specification, and how a program is put together from several files, table
  files and modules of the library.
- The library: its public names and what each one answers.
- The host interface of `streamlog run` and `streamlog ref run`: the line protocol, JSON at
  the boundary, the services of the module `host`, the files that `--write` writes, and the
  exit statuses.

**Normative since Beta**, that is since `1.0.0-beta.1`, for which the specification was closed at
v0.13.12. Where the implementation does something else than this document says, the implementation is
wrong and is repaired. In an alpha version (`0.x`) this document described the implementation, and both
could change.

**This document and the specification.** The specification decides which programs are
well-formed and well-typed, what they mean, and which traces a run may show. It leaves to
this document how a program is written: the spelling of every form, the words that this
spelling reserves besides those of §1.1 (*Restrictions of the concrete syntax*), and the
notation (§6, item 15). Where both speak of the same thing, the specification decides. A sign
such as §1.6 refers to a section of the specification.

**What Beta promises.** Two sentences say it, for every version from `1.0.0-beta.1` on:

1. *Promised* are which programs are accepted and what they mean, the written form of values (§1.2),
   the traces, the exit status with the diagnostic that §5 requires with it, and one way of running a program
   that shows all of these: `streamlog run <file>`, with its inputs on standard input, its outputs on standard
   output, and `--trace` for the whole trace.
2. *Not promised* are the other options of the commands, the layout of what `query` prints (the values in it
   have the written form), all that `explain` and `plan` print, the protocol of the workspace
   server `streamlog mcp`, and the test equipment, that is `streamlog conform` and the harness of §5.1.

What is in neither sentence nor in the table is not promised. A format in the table is promised, and the
option that asks for it is not. `explain` and `plan` show how an answer is
computed, which §4.3 leaves free. What a program exchanges with the module `host` is promised, as the types and
answers of every module of the library are. The parts of the first sentence, and what else is promised:

| Promised | Defined in |
| --- | --- |
| both grammars | [Lexical rules](#lexical-rules-both-syntaxes), [Formal syntax](#formal-syntax), [KL1-flavoured syntax](#kl1-flavoured-syntax), [Restrictions](#restrictions-of-the-concrete-syntax), [Operators and lists](#operators-and-lists), [Patterns and clause sets](#patterns-and-clause-sets), [Included files](#included-files), [Tables read from files](#tables-read-from-files) |
| what is accepted, and which traces a program may show | the specification (§1 to §3), for a program as this document reads it |
| the line protocol, JSON and TSV as written and read | [Host interface](#host-interface-of-streamlog-run-and-streamlog-ref-run) and [Values](#values); [JSON at the boundary](#json-at-the-boundary); [Formats](#formats) and [Encodings](#encodings) of table files; [Sets written to files](#sets-written-to-files) |
| the exit statuses, and that a deadlock and a waiting run are reported as §5 requires | [Exit statuses](#exit-statuses) |
| the command `streamlog run <file>` with `--trace` | [Host interface](#host-interface-of-streamlog-run-and-streamlog-ref-run) |
| limits only ever rise (10,000 levels of nesting, for example) | [Limits](#limits) |
| the published names and answers of the library | [The standard library](#the-standard-library) |

**Not promised** either:

- the wording of messages and warnings;
- which of several admissible traces a run shows;
- speed, memory use, and the device that computes a query;
- the text of reports on standard error;
- the interface for hosts in Rust, the crate `streamlog-host` ([Embedding](#embedding)), until `1.0.0`: from then on it is promised by
  semantic versioning, and everything in the other crates stays unpromised;
- the helpers of the library: a name of a module that [The standard library](#the-standard-library)
  does not list.

So a program that `1.0.0-beta.1` accepts is accepted by every later version and may show the
same traces. Every version is tested for it against the programs and traces in `corpus/`. There is
one exception: where the checker accepts a program that the specification refuses, the repair may
refuse it, and the CHANGELOG says so. That a program is refused is not promised: a later version may give a meaning to
a text that is no program today, in the places that §1.1 keeps free for it (*What a later
version may take*).

## Lexical rules (both syntaxes)

- The **name of a file** says its syntax: a name that ends in `.kl1` is read in the
  KL1-flavoured syntax, every other name in the formal one.
- A **source file** is UTF-8, unless it starts with a byte order mark: `EF BB BF` (UTF-8),
  `FF FE` (UTF-16LE), `FE FF` (UTF-16BE), `FF FE 00 00` (UTF-32LE) or `00 00 FE FF`
  (UTF-32BE), and is then read in that encoding, so a file an editor saved in UTF-16 reads
  as written. The mark is not part of the text, and each file of a program is read by its
  own mark. Bytes that are no character in the file's encoding stop the command with the
  line, column and byte (status 66 for the file the command is given, 65 for a file it
  includes); nothing is replaced. What the tools print is UTF-8.
- An **identifier** starts with a letter or `_` and continues with letters, digits, `_` and `'`.
  Letters are the characters with the Unicode property *Alphabetic*, and digits after the first
  character all those of the categories *Nd*, *Nl* and *No*, so `φ`, `ψ`, `r'`, `P₀` and `x²`
  are identifiers. The letter `ν` is the binder keyword and is never part of an identifier, so
  `(νc:int, 1)` reads as written. Two identifiers are the same if they have the same characters:
  nothing is normalized, and a combining mark is no letter, so `é` is one character in a name
  and never `e` with an accent after it.
- A **qualified name** `ns::name` is two identifiers joined by `::`, without spaces, and is
  one token; `a::b::c` is refused. The built-ins have qualified names in the **reserved
  namespaces** `int`, `rat`, `string`, `ord`, `set`, `list`, `option`, `pair`, `ch`, `fut`,
  `prom` and `std` (§1.1, §1.8): `int::add`, `ord::lt`, `set::card`. Nothing can be declared
  in a reserved namespace, and a name there that is not built in is not a predicate. In every
  other namespace a program declares qualified names like plain ones, for data types,
  constants, constructors, tables, predicates and procedures (since specification v0.11):
  `pred lists::len : +list(α) × −int`. The namespace is part of the spelling and nothing
  more: it opens no scope, and `lists::len` and `len` are two predicates. Variables, type
  parameters, channel names (those of `Ext` included) and future names are never qualified.
- An **integer** literal is a sequence of the digits `0` to `9`. Where a term may begin, a sign
  `-` before it is part of the literal, even with a space: `-3` and `- 3` are the same literal
  (*Operators and lists*). Integers have no size limit (§1.2): `18446744073709551616` is a
  literal like any other, and `007` is refused (*Restrictions*).
- A **rational** literal `n/d` is one token: digits, a slash and digits that are not zero,
  with no space in between, and a sign as for integers (§1.2). It denotes the quotient:
  `2/4` is the value `1/2`, and `4/2` is the value `2`, of type `rat`. `1/0` is not a
  literal and is refused where it is written. Any other `/` is the division of
  rationals: `3 / 4`, `x/2`.
- **Operators**: `+ - * /`, the comparisons `< =< > >= == \==` with the Unicode spellings
  `≤ ≥ ≠`, and `[ ]` for lists. `div` and `mod` are operators only between two operands and
  are not reserved. There are no other spellings: `<=`, `!=` and `\=` are refused.
- **The longest token is read** where several could begin: `x=<2` is `x =< 2`, and `p:-int` is
  `p :- int`, so a mode `-` after a colon needs a space, `pred p : -int`, or the sign `−`.
  `@gpu` is one token.
- A **type parameter** is written `α`, `β`, … (an identifier that starts with one of the letters
  `α` to `ω`, in a type) or `'a`, and a **name-free** one `⋄α` or `''a` (§1.9). The mark is part
  of the spelling: `α` and `⋄α` are different parameters, as are `'a` and `''a`. `'` and `''`
  are the ASCII spellings of no mark and of `⋄`: `'α` is `α`, `''α` is `⋄α`, and `⋄a` is `''a`.
  The name after the mark is an identifier without `'` in it. A data type whose name starts with
  such a letter could not be used, since its name in a type would be a parameter: choose
  another.
- A **string** literal is enclosed in double quotes and stands on one line. Its escapes are
  `\n` (a line break), `\t` (a tab), `\r` (a carriage return), `\0` (the character U+0000),
  `\\`, `\"`, and `\u{…}` with one to six hexadecimal digits for the character of that number;
  there are no others. Every other character stands for itself, `%` included. The tools write a
  string, in programs and in values, with `\\`, `\"`, `\n`, `\t` and `\r`, with `\u{…}` in lower
  case for every other control character (U+0000 to U+001F, U+007F to U+009F) and for U+2028,
  U+2029 and U+FEFF, and with every other character as it is. (Before 0.4.15 the escapes `\r`,
  `\0` and `\u{…}` were written and not read.)
- `%` starts a comment that runs to the end of the line. Some comments speak to the tools:
  `% events:` and the others of `streamlog test` (*Tests*, below).
- A **line** ends at LF, alone or after CR. A CR alone is white space and ends no line.
- White space, including line breaks, separates tokens and has no other meaning. It is
  every character with the Unicode property *White_Space*. A byte order mark that is not at
  the very beginning of the file is no white space, and is refused.

Every non-ASCII symbol has an ASCII spelling:

| Symbol | ASCII | | Symbol | ASCII |
| --- | --- | --- | --- | --- |
| `ν` | `new` | | `−` (mode) | `-` |
| `∃` | `exists` | | `×` | `*` |
| `⟨ ⟩` | `< >` | | `P₀ =` | `main =` or `P0 =` |
| `⋄α` | `''α` | | `≤ ≥ ≠` | `=< >= \==` |
| `⁺ ⁻` (ends) | `^+ ^-` | | `¬` | `not` before a name and `(` |

Except for `¬` and `P₀`, the two spellings are the same token, in both syntaxes: `−3` is the
literal `-3`, `a × b` is `a * b`, and `out⟨1>` is a send. In the other direction, `⟨` and `⟩`
are never comparisons.

## Formal syntax

In the grammars, a word or sign between `'` and `'` stands for itself, `[ x ]` is an optional
part, `x*` any number of them, `|` separates alternatives, and what follows after a wide space
is a remark. `ident`, `integer`, `rational` and `string` are the tokens above.

```
program ::= item*                                            one of them the initial process

item    ::= 'data' name [ '(' tparam (',' tparam)* ')' ] '=' alt ('|' alt)*
          | 'ext' ident ':' type (',' ident ':' type)*
          | 'Ext' ':' ident ':' type (',' ident ':' type)*
          | 'pred'  name ':' sig
          | 'table' name ':' sig [ ('rows' | 'row') row (',' row)* ] [ source ]
          | 'proc'  name ':' sig
          | name '(' pattern (',' pattern)* ')' ':-' [ guard '|' ] proc   clause
          | ('main' | 'P₀' | 'P0') '=' proc                    initial process
          | 'include' string                                   a file (*Included files*)
          | 'include' ident                                    a module of the library

name    ::= ident | qname                                    what a program declares and calls
qname   ::= ident '::' ident                                  one token (*Lexical rules*)
alt     ::= name [ '(' type (',' type)* ')' ]
sig     ::= param ('×' param)*
param   ::= '+' type | '−' type | 'prom' '(' type ')'
type    ::= 'int' | 'rat' | 'string' | tparam
          | name [ '(' type (',' type)* ')' ]                  a data type, at its type arguments
          | ('ch' | 'snd' | 'rcv') '(' msg ')'                 a channel, its send end, its receive end
          | 'fut' '(' type ')' | 'set' '(' type ')'
msg     ::= type [ ';' 'prom' '(' type ')' (',' 'prom' '(' type ')')* ]   a message type (v0.13)
tparam  ::= α | ⋄α | 'a | ''a                                 one token (*Lexical rules*)
row     ::= '(' cell (',' cell)* ')'
cell    ::= integer | rational | string | name | '(' cell ')'   a literal, or a constant
source  ::= 'from' string ( 'format' string | 'encoding' string )*   (*Tables read from files*)
pattern ::= a term without operators                          (*Patterns and clause sets*)
guard   ::= ( '(' '∃' ident ':' type ')' )* cond              in the clauses of a procedure only

proc    ::= seq [ '|' proc ]
seq     ::= '0'
          | 'if' cond 'then' seq 'else' seq
          | 'on' chan '(' ident [ ';' ident (',' ident)* ] ')' 'then' seq 'else' seq
                                                               a conditional receive (v0.13)
          | '(' 'ν' ident ':' msg ',' capacity ')' seq         new channel
          | '(' 'ν' ident ':' type ')' seq                     new future
          | '(' '∃' ident ':' type ')' seq
          | '(' proc ')'
          | action '.' seq
capacity ::= integer                                         1 to 4,294,967,295

chan    ::= ident [ '⁺' | '⁻' ]                                 a channel, or one of its ends (v0.13)
action  ::= chan '⟨' term [ ';' cap (',' cap)* ] '⟩'           send, with capabilities (v0.13)
          | ident '(' actual (',' actual)* ')'                 receive, or call
          | chan '(' ident [ ';' ident (',' ident)* ] ')'      receive, with capabilities (v0.13)
          | equation | '(' equation ')'
          | 'wait' ident '(' ident ')'
          | 'spawn' name '(' actual (',' actual)* ')'
          | 'group' cap name '(' actual (',' actual)* ')'      a call in a new group (v0.13)
          | 'once' atom | 'once' '(' cond ')'
          | '¬' query | 'not' call                             a negated call, in a pure clause
equation ::= term '=' term
          | term cmp term                                      a comparison, in a pure clause
          | term '=' [ 'tabled' | '@gpu' ] 'all' '(' term ':' cond ')'
          | term '=' agg '{' [ tvar (',' tvar)* ] '|' query '}'  an aggregate, in a pure clause
          | ident '!' ':=' term | ident ':=' term              bind
agg     ::= 'count' | 'sum' | 'min' | 'max'
tvar    ::= ident ':' type                                    a tuple variable and its type

actual  ::= term | ident '!'
cap     ::= ident '!' | ident                                 a capability: φ! or a promise variable
cond    ::= atom ('.' atom)*                                  one atom, or a sequence
atom    ::= query | term cmp term | term '=' term
cmp     ::= '<' | '=<' | '≤' | '>' | '>=' | '≥' | '==' | '\==' | '≠'
query   ::= call | '(' query ')'
call    ::= name '(' term (',' term)* ')'                     of a predicate, a table or a built-in
term    ::= term ('+' | '-') product | product
product ::= product ('*' | '/' | 'div' | 'mod') unary | unary
unary   ::= '-' unary | primary
primary ::= name | integer | rational | string | name '(' term (',' term)* ')'
          | ident ('⁺' | '⁻')                                  an end of a channel (v0.13)
          | '{' [ term (',' term)* ] '}'                       a set value
          | '[' [ term (',' term)* [ '|' term ] ] ']'          a list
          | '(' term ')' | '(' term ':' type ')'               a group, a type ascription
```

Notes.

- **How identifiers are resolved.** The formal syntax does not mark variables. An identifier
  denotes the innermost binder of that spelling: a clause parameter, `∃`, `ν`, or the variable
  of a receive or a `wait`. Otherwise it denotes a constant, a constructor or an environment
  channel. In a clause head the rule is the same: an identifier is a constant if one of that
  spelling is declared, and otherwise a variable of the clause, so a misspelt constant is a
  variable that matches everything (*Patterns and clause sets*). Binding a spelling again shadows the outer binder, which is α-renaming (§2.1);
  when a program is printed, the inner binder appears with a numeric suffix (`x_1`).
- **Names.** `name` in a declaration, a call or a term may be qualified; variables, channels
  and futures (`ident`) never are. `ident` in the grammar is any word that is not reserved
  (*Restrictions of the concrete syntax*).
- **A parenthesis where an action begins** opens an equation, a comparison, a bind or a
  process as a whole, up to its closing parenthesis. An equation whose left side starts with a
  parenthesis is therefore written in parentheses itself: `((x + 1) * 2 = y) . …`, not
  `(x + 1) * 2 = y . …`. After `once` a parenthesis likewise opens the condition:
  `once ((x + 1) * 2 == y)`. After `if`, `=` and in the arguments of a call nothing of the
  kind is needed. No other action stands in parentheses: `(out⟨1⟩) . 0` is refused.
- **`0` ends a sequence**, except before `=`, a comparison, `+`, `-`, `*` and `/`, where it is the
  number: `0 = x . 0`. An action that begins with `0 div` or `0 mod` is written in
  parentheses, `(0 div 2 = x)`, and so is one that begins with a variable called `on` or
  `group` before `div` or `mod`.
- **`if` and `on` end the sequence they are in.** `P | Q` binds weaker than both:
  `if c then P else Q | R` is `(if c then P else Q) | R`, and a branch that is a parallel
  composition is written in parentheses.
- **`f(e, …)` as an action** is a receive `c(x)` if `f` is a channel (a bound name, a variable
  or an environment channel), a procedure call if `f` is declared by `proc`, and a pure call
  in the body of a pure clause.
- **Bind.** `φ! := t` binds a future of the scope through its capability. Inside a procedure,
  a promise parameter `u` is written without the mark: `u := t`. In a call, `φ!` passes the
  capability of a future and `u` passes a promise parameter on.
- **Pure clause bodies** are written like processes and may contain only `∃`, equations
  between terms, comparisons, pure calls, negated calls and aggregates, ending in `0`.
- **Negated calls and aggregates** (specification v0.12, §1.4). `¬item(x)`, in ASCII
  `not item(x)`, succeeds when the call has no answer; every argument must be ground before it,
  and it binds nothing. `(n = count{y:node | move(x, y)})` binds `n` to the number of answers of
  the atom for the values of its other variables (the *group*, here `x`), which must be ground
  before it; `sum`, `min` and `max` take the first tuple variable's values, and
  `count{| item(1)}`, with no tuple variable, gives `1` or `0`. The tuple variables are bound in
  the atom only, each with its type, and stand at its output positions. Answers are counted as a
  set: two that are alike in every tuple variable are one (§3.4). A position whose value does
  not matter is given a tuple variable, `min{q:rat, x:node | cost(x, q)}`; `_` there would
  belong to the group. A clause must not use a predicate of its own recursive group in either
  (stratification, §1.6). Neither stands in a process or in a condition: give the question a
  predicate of its own. `not`, `count`, `sum`, `min` and `max` are not reserved: `not` is the
  negation only where a goal begins and a name and `(` follow it (`not (item(x))` would be a
  call of `not`), and the four words are aggregates only right after `t =` and before `{`. The
  checker accepts and rejects them as the specification says (0.2.23), the reference machine
  runs them (`streamlog ref run`, 0.2.24), and so does the parallel runtime (`streamlog run`,
  `streamlog query`, a host in Rust; 0.2.25): a negated call or an aggregate whose search
  never ends leaves its task searching. A `tabled all` over a predicate that only v0.12 makes
  eligible runs on both machines (the parallel runtime since 0.2.26: it computes `ext(p)(V̄)`
  when the query first asks, at the values of the relation positions, and keeps it while some
  task holds those sets: since 0.2.39 it is released once none does). An `@gpu all` over one
  runs on both machines (the parallel runtime since 0.2.28 for negated calls, which the bulk
  engine evaluates as anti-joins on every device; since 0.2.29 for aggregates and computed
  values, which the devices compute themselves since 0.2.36 when they are counts, least and
  greatest values, sums of integers and the five integer built-ins `int::add`, `int::sub`,
  `int::mul`, `int::div`, `int::mod`, while the CPU computes the predicates that make other
  values (rationals, strings, sets) at load and the bulk engine reads them as tables; and since
  0.2.32 for relation positions: an instance is computed when a batch first names it, on the device of the run,
  and since `1.0.0-beta.13` for the constants alone that the queries name, where that is possible and
  pays, `docs/device-abi.md`, *Instances*).
  `streamlog explain` shows the derivations of their answers (0.2.27, *Explanations*);
  `streamlog plan` shows a negated call as an anti-join, an aggregate as a reduction, a built-in
  as a computation, and a predicate computed on the CPU as a table.
- **Ends, capabilities in messages, `on` and groups** (specification v0.13, §1.2–§1.5). A
  channel bound by `(νc:μ, κ)` has a send end `c⁺` and a receive end `c⁻`, in ASCII `c^+`
  and `c^-`, of the types `snd(μ)` and `rcv(μ)`; `c` itself has the type `ch(μ)` and
  serves for both, as before v0.13. A send takes `ch` or `snd`, a receive `ch` or `rcv`,
  and there is no subtyping: where `snd(int)` is wanted, write `c⁺`. A channel of `Ext`
  and a variable have no ends. A message type `int ; prom(int)` carries a capability with
  each message: `c⟨0 ; φ!⟩` moves `φ!` into the message, and `c(x ; u)` receives it under
  the promise variable `u`, which the receiver must then use exactly once.
  `on c⁻(x) then P else Q` receives if a message comes and takes `Q` at the end of the
  stream; `x` and the received capabilities are bound in `P` only. `group φ! q(ē)` runs
  the call in a new task and a new group, and resolves `φ` with `std::done` or
  `std::failed(e)` when its last member has gone; `φ!` moves to the group. The prelude
  gains `std::error` and `std::outcome`, below. `on` and `group` are not reserved: `on` is
  the conditional receive only where a process begins and a name follows it, `group` only
  where an action begins and a name follows it. The checker accepts and rejects all of it
  as v0.13 says (0.3.7), and the reference machine runs it (`streamlog ref run`, 0.3.8):
  closing, failure marks, the queues of channels that no one can receive from emptied with
  their promises poisoned `dropped`, groups that report their outcome when their last
  member has gone, members removed one by one after a failure, and the label `caught(e)`.
  The parallel runtime runs all of it (`streamlog run`): groups and `on` since 0.3.10, ends
  and capabilities in messages since 0.3.11. It keeps books of which task, message and
  future holds which name, and decides from them whether a channel is closed or abandoned.
  It is exact where it matters: a send on `c⁺` that finds room on a channel that no one can
  receive from fails with `closed`, as §3 says, although §5 would allow it to see
  abandonment later (contract case C13). The books cost time on every step, so only a
  program whose initial process can reach an end or a capability in a message keeps them. A
  channel used through its one name never closes while someone waits on it, so every
  program of v0.12 keeps its meaning.
- **Operators** stand only where their calls have a place (*Operators and lists*): not in
  a clause head, a set value, a table row, or the template or destination of an all form.
- **Tables.** The rows follow the signature; a table without `rows` is empty.
  After `rows` stands at least one row, and no comma after the last. A cell is a
  literal, with its sign, or a constant (`nil` and `none` included): no variable, and no
  constructor with arguments, list or set. Rows are a set:
  their order in the file has no meaning (§1.6). A table may also read rows from a file,
  `from "edges.tsv"` after its rows (*Tables read from files*); `format` and `encoding` may
  follow in either order, each once.
- **`∃` and `ν` binders** are always parenthesized, as in the specification, and scope over
  the rest of the sequence.
- **Built-ins** are called like declared pure predicates, inside a clause body or as the
  query of `once`, `if` and the `all` forms, never as an action of their own (§1.8, §3.4).
  Their `+` arguments must be ground at the call, as for every pure call.
- **Type parameters** (§1.9). A data declaration lists its parameters:
  `data tree(α) = leaf | node(tree(α), α, tree(α))`. A `pred` or `proc` does not list them:
  its parameters are those that occur in its signature, `pred len : +list(α) × −int`, and
  the types written in its clauses may mention them and no other. Tables, environment
  channels, the initial process and GPU-eligible predicates have closed types. A use of a
  declaration of the same recursive group must be at the user's own parameters, possibly
  permuted (no polymorphic recursion).
- **The prelude** (§1.9) is part of every program and is not written:
  `data list(α) = nil | cons(α, list(α))`, `data option(α) = none | some(α)`,
  `data pair(α, β) = pair(α, β)`, and since v0.13
  `data std::error = std::fail | std::poisoned(std::error) | std::closed | std::dropped | std::aborted`
  and `data std::outcome = std::done | std::failed(std::error)`. Its names are reserved;
  the names of the two new types are qualified, so `done` and `failed` stay free for
  programs.
- **Ascriptions** `(t : τ)` say which type a term has where the program would otherwise not
  say it (§1.3, §2.7): `len((nil : list(int)), n)`, `ord::eq(({} : set(int)), {})`. They
  are removed before the program runs and change nothing else. The printers keep them.
- **Determined instances** (§2.7). Each clause and the initial process must fix the type
  of every term in it. `nil`, `{}` and the instance of a call of a predicate with
  parameters are found from the other terms; where nothing fixes them the program is
  rejected with *open instance*, naming the term, and an ascription or a typed variable
  repairs it. Integer literals have the types `int` and `rat` and are read at `int` where
  that is possible (`set::card({1, 2}, n)`), at `rat` otherwise (`rat::add(q, 1, p)`). This
  is the one default; nothing else is chosen for the program.

Example 2 of the specification, as it appears there:

```sl
data node = a | b | c | d
Ext: report : ch(set(node))

table edge : −node × −node          rows (a,b), (b,c), (c,d)
pred  path : −node × −node
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:node) edge(x, z) . path(z, y) . 0

P₀ = (∃s:set(node)) (∃y:node) (s = @gpu all(y : path(a, y))) . report⟨s⟩ . 0
```

### The forms of the formal syntax in programs

Every form of the grammar occurs in one of these programs. The line `% events:` says what a
run shows (*Tests*); the tests of StreamLog run all of them, and hold this document and the
implementation together.

Data types, tables, pure clauses, a negated call, a list with a rest:

```sl
% events: size!3 ends!{c} names!cons("x",nil) ✓
data node = a | b | c
data tree(α) = leaf | fork(tree(α), α, tree(α))
ext size : ch(int), ends : ch(set(node))
Ext: names : ch(list(string))

table edge : −node × −node  rows (a, b), (b, c)
table cost : −node × −rat  row (a, 1/2), (b, -3)

pred nodes : +tree(α) × −int
nodes(leaf, 0) :- 0
nodes(fork(l, _, r), n) :- (∃i:int) (∃j:int) nodes(l, i) . nodes(r, j) . n = i + j + 1 . 0

pred leaves : +node
leaves(x) :- edge(x, _) . 0

pred sink : −node
sink(x) :- edge(_, x) . ¬leaves(x) . 0

main = (∃n:int) (∃s:set(node)) (∃y:node)
    once nodes(fork(fork(leaf, 1, leaf), 2, fork(leaf, 3, leaf)), n) . size⟨n⟩ .
    s = all(y : sink(y)) . ends⟨s⟩ .
    names⟨["x" | []]⟩ . 0
```

Included files, a table read from a file, aggregates, and conditions of several atoms. The
file `shapes.sl`:

```sl shapes.sl
data geo::shape = geo::dot | geo::rect(int, int)
pred geo::area : +geo::shape × −int
geo::area(geo::dot, 0) :- 0
geo::area(geo::rect(w, h), n) :- n = w * h . 0
```

The file `edges.tsv`, with a tab between the cells:

```text edges.tsv
a	b
b	c
```

The program:

```sl
% events: out!4 out!2 out!-3 out!5 ✓
include listkit
include "shapes.sl"
data node = a | b | c
Ext: out : ch(int)

table edge : −node × −node  rows (c, a)  from "edges.tsv" format "tsv" encoding "utf-8"
table num : −int  rows (1), (5), (-3)

pred outdegree : +node × −int
outdegree(x, n) :- (n = count{y:node | edge(x, y)}) . 0
pred lowest : −int
lowest(n) :- n = min{x:int | num(x)} . 0
pred highest : −int
highest(n) :- n = max{x:int | num(x)} . 0
pred total : −int
total(n) :- n = sum{x:int | num(x)} . 0
pred isolated : +node
isolated(x) :- not edge(x, b) . not edge(x, c) . 0

P₀ = (∃n:int) (∃l:int) (∃h:int) (∃m:int) (∃t:int)
    once geo::area(geo::rect(2, 2), n) . out⟨n⟩ .
    once (isolated(c) . outdegree(c, m) . listkit::length([a, b], l)) . out⟨l⟩ .
    once lowest(t) . out⟨t⟩ . once highest(h) . out⟨h⟩ . 0
```

Channels and their ends, futures, promises in messages, a clause set with a guard, `on` and
groups. Three orders of the events are possible:

```sl
% events: out!7 log!"end" out!1 ✓
% events: log!"end" out!7 out!1 ✓
% events: log!"end" out!1 out!7 ✓
data job = add(int, int) | stop
Ext: out : ch(int), log : ch(string)

proc worker : +rcv(job ; prom(int))
worker(k) :- on k(j ; u) then serve(j, u, k) . 0 else log⟨"end"⟩ . 0

proc serve : +job × prom(int) × +rcv(job ; prom(int))
serve(add(x, y), u, k) :- (∃z:int) int::add(x, y, z) . z > 0 | u := z . worker(k) . 0
serve(_, u, k) :- u := 0 . worker(k) . 0

proc ask : +snd(job ; prom(int))
ask(k) :- (νg:int) g! := 3 . wait g(y) .
    (νf:int) k⟨add(y, 4) ; f!⟩ . show(f) . 0

proc show : +fut(int)
show(f) :- wait f(x) . out⟨x⟩ . 0

P0 = (νc:job ; prom(int), 2) (νd:std::outcome) (νm:int, 1)
    group d! worker(c⁻) . spawn ask(c⁺) .
    wait d(_) . (m⟨1⟩ . 0 | m(x) . out⟨x⟩ . 0)
```

The three all forms, the comparisons and the operators:

```sl
% events: out!{2,3} out!{2,3} out!{1} say!"b" ✓
Ext: out : ch(set(int)), say : ch(string)
table edge : −int × −int  rows (1, 2), (2, 3), (3, 1)
pred path : −int × −int
path(x, y) :- edge(x, y) . 0
path(x, y) :- (∃z:int) edge(x, z) . path(z, y) . 0
pred small : −int
small(x) :- (∃y:int) edge(x, y) . x =< 2 . x ≤ 2 . x < 3 . 2 > x . 3 >= x . 3 ≥ x . x == 1 . x \== 0 . x ≠ 5 . 0

main = (∃s:set(int)) (∃t:set(int)) (∃u:set(int)) (∃y:int)
    (s = tabled all(y : path(1, y) . y mod 4 > 1)) . out⟨s⟩ .
    (t = @gpu all(y : path(1, y) . y > 1)) . out⟨t⟩ .
    (u = all(y : small(y))) . out⟨u⟩ .
    if ({} : set(int)) = {1} . 7 div 2 == 3 then say⟨"a"⟩ . 0
    else ((-1 / 2 : rat) = -1/2) . say⟨"b"⟩ . 0
```

Three texts that are refused: a decimal, an action in parentheses, and a chain of comparisons.

```sl
% expect-error: is not a number here
Ext: out : ch(rat)
main = out⟨1.5⟩ . 0
```

```sl
% expect-error: expected `.`
Ext: out : ch(int)
main = (out⟨1⟩) . 0
```

```sl
% expect-error: chain
main = if 1 < 2 < 3 then 0 else 0
```

## KL1-flavoured syntax

Variables start with an upper-case letter or `_`. Every other identifier is a symbol: a data
type, constructor, predicate, procedure or environment channel. (Upper-case are the characters
with the Unicode property *Uppercase*; a letter of a script without case begins a symbol.) Names
of channels and futures are bound like variables and are capitalised too. Declarations are
directives, goals are separated by commas, and every item ends with a full stop.

```
program ::= item*

item    ::= ':-' decl '.'
          | name '(' pattern (',' pattern)* ')' [ ':-' [ guard '|' ] body ] '.'   clause
          | 'main' ':-' body '.'                               initial process
          | ':-' 'include' '(' string ')' '.'                  a file (*Included files*)
          | ':-' 'include' '(' ident ')' '.'                   a module of the library

decl    ::= 'data' name [ '(' tparam (',' tparam)* ')' ] '=' alt ('|' alt)*
          | 'ext' ident ':' type (',' ident ':' type)*
          | 'pred'  name '(' param (',' param)* ')'
          | 'table' name '(' param (',' param)* ')' [ '=' '{' [ row (',' row)* ] '}' ] [ source ]
          | 'proc'  name '(' param (',' param)* ')'

body    ::= seq [ '|' body ]
seq     ::= 'true'
          | 'if' cond 'then' seq 'else' seq
          | 'on' chan '?' recv 'then' seq 'else' seq          a conditional receive (v0.13)
          | '(' body ')'
          | 'new' Var ':' 'ch' '(' msg ',' capacity ')' [ ',' seq ]
          | 'new' Var ':' 'fut' '(' type ')' [ ',' seq ]
          | 'exists' Var ':' type [ ',' seq ]
          | goal [ ',' seq ]

goal    ::= chan '!' term                                      send
          | chan '!' '(' term ';' cap (',' cap)* ')'          send, with capabilities (v0.13)
          | chan '?' recv                                      receive
          | Var '!' ':=' term | Var ':=' term                  bind
          | 'wait' '(' Var ',' Var ')'
          | 'spawn' name '(' actual (',' actual)* ')'
          | 'group' cap name '(' actual (',' actual)* ')'      a call in a new group (v0.13)
          | 'once' atom | 'once' '(' cond ')'
          | name '(' actual (',' actual)* ')'                  call
          | term '=' term
          | term cmp term                                      a comparison, in a pure clause
          | term '=' [ 'tabled' | '@gpu' ] 'all' '(' term ':' cond ')'
          | '¬' query | 'not' call                             a negated call, in a pure clause
          | term '=' agg '{' [ ktvar (',' ktvar)* ] '|' query '}'   an aggregate, in a pure clause
Var     ::= an ident that starts with an upper-case letter or '_'
ktvar   ::= Var [ ':' type ]                                  the type may be left to inference
chan    ::= Var [ '⁺' | '⁻' ] | ident                          a channel, or one of its ends (v0.13);
                                                               a channel of 'ext'
recv    ::= Var | '(' Var ';' Var (',' Var)* ')'             with the capabilities of the message
cond    ::= atom (',' atom)*
guard   ::= cond                                               in the clauses of a procedure only
```

`name`, `tparam`, `alt`, `param`, `type`, `msg`, `capacity`, `cap`, `row`, `source`, `actual`,
`atom`, `cmp`, `query`, `call`, `agg`, `term` and `pattern` are as in the formal syntax, with
`-` for the output mode and with `Var` for every name that stands for a variable, a channel
bound by `new`, or a future.

- **`true`** is the empty sequence. Nothing follows it in its sequence, so it is the last goal.
  It is not reserved: a constant may be called `true`, `true = X` is an equation, and a
  predicate or procedure of that name is called after `once` or `spawn`.
- **Parentheses.** `( … )` where a goal begins is a body, and ends the sequence it is in, unless
  it begins the left side of an equation or a comparison: `(X + 1) * 2 = Y, …`. An equation
  is not written in parentheses of its own when a goal follows it. After `once` a parenthesis
  opens the condition: `once ((X + 1) * 2 == Y)`.
- **`0`** has no meaning of its own here, and `on`, `group`, `not` and the words of the aggregates
  are recognized as in the formal syntax.
- **A clause without a body** has no `:-`: `edge(a, b).` The initial process always has one:
  `main :- true.`

### Desugaring

| KL1-flavoured | Formal |
| --- | --- |
| `G₁, G₂, …, Gₙ` | `G₁ . G₂ . … . Gₙ . 0` |
| `true`, or a clause without a body | `0` |
| `C ! t` | `c⟨t⟩` |
| `C ? X` | `c(x)` |
| `C⁺ ! (t ; F!)`, `C⁻ ? (X ; U)` | `c⁺⟨t ; φ!⟩`, `c⁻(x ; u)` |
| `on C ? X then S₁ else S₂` | `on c(x) then P₁ else P₂` |
| `group F! q(…)` | `group φ! q(…)` |
| `wait(F, X)` | `wait φ(x)` |
| `F! := t`, `U := t` | `φ! := t`, `u := t` |
| `new C : ch(τ, κ), …` | `(νc:τ, κ) …` |
| `new C : ch(τ ; prom(σ), κ), …` | `(νc:τ ; prom(σ), κ) …` |
| `new F : fut(τ), …` | `(νφ:τ) …` |
| `exists X : τ, …` | `(∃x:τ) …` |
| `( B₁ \| B₂ )` | `( P₁ \| P₂ )` |
| `if q then S₁ else S₂` | `if q then P₁ else P₂` |
| `:- table t(…) = {rows}.` | `table t : … rows …` |
| `:- table t(…) from "t.tsv".` | `table t : … from "t.tsv"` |
| `not item(X)` | `¬item(x)` |
| `N = count{Y \| move(X, Y)}` | `(n = count{y:node \| move(x, y)})`, the type inferred |

`if` and a parenthesized body end the sequence they are in, as `if` and `|` do in the core:
the branches of an `if` run to the end of the clause, and nothing can follow `( … | … )`.

### Implicit variables

A variable that no binder introduces is bound by `∃` **at the front of its clause body**.
The binders are added in the order in which the variables first appear in the text. A
variable is introduced by a binder if it is a clause parameter, is bound by `new` or
`exists`, or is the variable of a receive `C ? X` or of `wait(F, X)`.

The type of an implicit variable is inferred from the declarations by the equations the
typing rules state: the parameter type of a call or query in which it is an argument (at
a fresh instance of the callee's type parameters), the argument type of a constructor
around it (at a fresh instance of its data type), the payload type of a channel or future
it is sent on, received from or bound to, the other side of an equation, the element type
of a collection (`D = all(T : q(…))` relates `D : set(τ)` and `T : τ`), the signature of a
built-in (`set::insert(X, S, T)` relates `X : τ`, `S : set(τ)` and `T : set(τ)`), and an
ascription. The equations of a clause are solved together, so the order of the goals does
not matter; an integer literal whose type nothing else fixes is read at `int`, as §2.7
reads it. If the type is still not determined, the program is rejected with a request to
write the binder: `exists X : τ`.

The tuple variables of an aggregate are not implicit variables of the clause: they are
bound in the atom of the aggregate only, where the same inference gives them their types
from the atom's signature (`count{Y | move(X, Y)}` gives `Y : node`). A tuple variable
whose type the atom does not fix is written with it, `count{Y : node | …}`.

The inference only chooses the annotation. The program that results is then checked by the
rules of the specification like any other, so a wrong guess is impossible: it would be a
type error.

To bind a variable somewhere other than at the front of the clause, write `exists`.

Example 2 again:

```kl1
:- data node = a | b | c | d.
:- ext report : ch(set(node)).

:- table edge(-node, -node) = {(a,b), (b,c), (c,d)}.
:- pred path(-node, -node).
path(X, Y) :- edge(X, Y).
path(X, Y) :- edge(X, Z), path(Z, Y).

main :- S = @gpu all(Y : path(a, Y)), report ! S.
```

Here `Z` in the second clause and `S`, `Y` in `main` are implicit; the program is the same
core program as the formal version above, up to the spelling of variables.

### The forms of the KL1-flavoured syntax in programs

The same for this syntax. The first program reads `edges.tsv` as above and includes the file
`shapes.kl1`:

```kl1 shapes.kl1
:- data geo::shape = geo::dot | geo::rect(int, int).
:- pred geo::area(+geo::shape, -int).
geo::area(geo::dot, 0).
geo::area(geo::rect(W, H), N) :- N = W * H.
```

```kl1
% events: size!3 ends!{c} low!3 say!"small" ✓
:- include(listkit).
:- include("shapes.kl1").
:- data node = a | b | c.
:- data tree(α) = leaf | fork(tree(α), α, tree(α)).
:- ext size : ch(int), ends : ch(set(node)).
:- ext low : ch(int), say : ch(string).

:- table edge(-node, -node) = {(a, b)} from "edges.tsv" format "tsv" encoding "utf-8".
:- table cost(-node, -rat) = {(a, 1/2), (b, -3)}.

:- pred nodes(+tree(α), -int).
nodes(leaf, 0).
nodes(fork(L, _, R), N) :- nodes(L, I), nodes(R, J), N = I + J + 1.

:- pred leaves(+node).
leaves(X) :- edge(X, _).
:- pred sink(-node).
sink(X) :- edge(_, X), not leaves(X), ¬leaves(X).
:- pred measures(-int, -int, -rat, -rat).
measures(N, S, L, H) :- N = count{X, Y | edge(X, Y)}, S = sum{A | listkit::elem(A, [1, 2, 1])},
    L = min{Q, X | cost(X, Q)}, H = max{Q, X : node | cost(X, Q)}.

main :- once nodes(fork(fork(leaf, 1, leaf), 2, fork(leaf, 3, leaf)), N), size ! N,
    S = all(X : sink(X)), ends ! S,
    once (measures(_, T, _, Q), Q * 2 == 1), low ! T,
    if geo::area(geo::rect(2, 2), 4), N - 1 >= 2 then say ! "small" else true.
```

```kl1
% events: out!7 log!"end" out!1 ✓
% events: log!"end" out!7 out!1 ✓
% events: log!"end" out!1 out!7 ✓
:- data job = add(int, int) | stop.
:- ext out : ch(int), log : ch(string).

:- proc worker(+rcv(job ; prom(int))).
worker(K) :- on K ? (J ; U) then serve(J, U, K) else log ! "end".

:- proc serve(+job, prom(int), +rcv(job ; prom(int))).
serve(add(X, Y), U, K) :- int::add(X, Y, Z), Z > 0 | U := Z, worker(K).
serve(_, U, K) :- U := 0, worker(K).

:- proc ask(+snd(job ; prom(int))).
ask(K) :- new G : fut(int), G! := 3, wait(G, Y),
    new F : fut(int), K ! (add(Y, 4) ; F!), wait(F, X), out ! X.

main :- new C : ch(job ; prom(int), 2), new D : fut(std::outcome), new M : ch(int, 1),
    group D! worker(C⁻), spawn ask(C⁺), wait(D, _), (M ! 1 | M ? X, out ! X).
```

```kl1
% events: out!{2,3} out!{2,3} out!{1} say!"b" ✓
:- ext out : ch(set(int)), say : ch(string).
:- table edge(-int, -int) = {(1, 2), (2, 3), (3, 1)}.
:- pred path(-int, -int).
path(X, Y) :- edge(X, Y).
path(X, Y) :- edge(X, Z), path(Z, Y).
:- pred small(-int).
small(X) :- edge(X, _), X =< 2, X ≤ 2, X < 3, 2 > X, 3 >= X, 3 ≥ X, X == 1, X \== 0, X ≠ 5.

main :- S = tabled all(Y : path(1, Y), Y mod 4 > 1), out ! S,
    T = @gpu all(Y : path(1, Y), Y > 1), out ! T,
    U = all(Y : small(Y)), out ! U, exists B : rat, B = -1 / 2,
    if ({} : set(int)) = {1}, 7 div 2 == 3 then say ! "a" else say ! "b".
```

Refused, since nothing can follow `( … | … )`:

```kl1
% expect-error: nothing can follow a parenthesized body
:- ext out : ch(int).
main :- (out ! 1 | out ! 2), out ! 3.
```

## Restrictions of the concrete syntax

- **Reserved words.** These cannot be declared or bound: `member`, `tup`, `all`, `tabled`,
  `once`, `if`, `then`, `else`, `wait`, `spawn`, `new`, `exists`, `data`, `ext`, `Ext`, `pred`,
  `table`, `proc`, `rows`, `row`, `main` and `include`. The specification reserves eight of them
  (§1.1: `member`, `tup`, `all`, `tabled`, `once`, `if`, `wait`, `spawn`), this concrete syntax
  the others. Every other word that has a meaning somewhere is recognized by its position and
  may be declared and bound: `on`, `group`, `not`, `count`, `sum`, `min`, `max`, `div`, `mod`,
  `from`, `format`, `encoding`, `true`, and `P0` and `P₀` where no `=` follows.
- **The names of the built-in types are reserved as names of data types** (§1.1): `int`,
  `rat`, `string`, `set`, `ch`, `snd`, `rcv`, `fut` and `prom`. Everything else may have them
  since 0.4.12: a predicate, a procedure, a constant, a variable or a channel may be called
  `set` or `fut`, for a type stands only where no other name can.
- **No later version reserves another word** (§1.1, *What a later version may take*). A later
  form begins where the text is no program today, for example with a word before a name where a
  goal or an action begins, or before `all`. It cannot begin with a word and `(`, which is a
  call. Later built-ins and types get qualified names in the reserved namespaces.
- **A number directly followed by a full stop and a digit is refused** (§1.1, since 0.4.12):
  `1.0`, `-1.0`, `3/4.0`. In the formal syntax `x = 1.0` was `x = 1 . 0` before, which would have
  closed the way for decimal literals (§6, item 14). Write `1 . 0`, `1 .0` or `1. 0` to end the process
  after a number. A name may end in a digit: `x1.0` is `x1 . 0`.
- **A number directly followed by a letter or `_` is refused** (§1.1, since 0.4.15): `1then`, `2x`,
  `1e5`, `1_000`. It was read as two words, which would have closed the way for numerals with an
  exponent, a base, a unit or separated digits. Write a space between the two. `x1then` is a name.
  The specification speaks of a letter; `_` is refused by this syntax, where a name can begin with it.
- **A numeral has no leading zero**, except `0` itself (§1.2, since 0.4.17): `00`, `007`, `01/2` and `1/02` are
  refused, in a program and in an input line. `-0` is `0`. The cells of a table file (*Formats*) and
  `string::to_int` read digits that others wrote, and take leading zeros.
- **A data type has no name that begins with a small Greek letter** (since 0.4.17): where a type stands,
  such a name is a type parameter (§1.9), so nothing could have the declared type. A qualified name may
  have one after the `::`.
- **A receive binds a variable without parentheses of its own** (since 0.4.17): `c(x)`, and not `c((x))`.
  In a call, `p((x))` is `p(x)`.
- **The names of the prelude are reserved** (§1.1, §1.9): `list`, `option` and `pair` are
  not names of declared data types, and `nil`, `cons`, `none`, `some` and `pair` are not
  declared as constants, constructors, predicates or procedures. Data type names and type
  parameters occur in types only, so a variable may be called `list`.
- **Symbol classes are disjoint** (§1.1). A spelling is at most one of: constructor,
  environment channel, pure predicate, procedure. A binder cannot reuse the spelling of one
  of them.
- **Arity.** Predicates and procedures have at least one parameter. A constant is a
  constructor without arguments and is written without parentheses.
- **Base types** are `int`, the integers without a size limit, `rat`, the rational numbers,
  exact and without bounds, and `string`, sequences of Unicode scalar values compared one by
  one, without Unicode normalization (§1.2). The integers are among the rationals: the
  rational with denominator one is the integer, one value, and `int` and `rat` meet only
  through the built-ins (`rat::of_int`, `rat::floor`), never by conversion.
- **Set values may be written in a program** (§1.3), and are normalized: `{2, 1, 2}` is the
  set `{1, 2}`. Their elements must be values: a set with a variable or a name in it is not
  a term, because sets are never unified element by element. Build such a set with `all`
  or with the set built-ins (`set::insert(x, {}, s)`).
- **Exactly one initial process.**
- **Nesting.** A program nests at most 10,000 levels: each argument of a term, each type inside
  a type, each action of a sequence, each binder, each branch of an `if` and each parallel
  component opens one level, and so does each implicit variable of a KL1 clause. A deeper
  program is refused with a diagnostic (status 65). List notation and a set value open one level
  however many elements they have, and `cons(1, cons(2, …))` one for each. Values have no such bound:
  those built at run time, those a host in Rust offers, and since 0.4.18 those of an
  input line are as deep as memory allows, so a list of any length that a run has written can be read.

### Limits

These are the limits of the tool. A later version may raise one and never lowers it. Integers,
strings, lists, sets, and the number of declarations, rows and parameters have no limit of their
own: they end where the memory does (`--max-memory`).

| What | Limit | Beyond it |
| --- | --- | --- |
| levels of nesting in a program and a query (*Nesting*, above) | 10,000 | the program is refused (status 65) |
| capacity of a channel | 1 to 4,294,967,295 | the program is refused |
| levels of nesting in JSON, in a table file and in an input line of `--io json`: each array and each object is one, so a constructor with arguments is two, and an input line is one itself | 1,000 | the file is refused; an input line is reported and skipped |
| exponent of a decimal in a table file and in JSON | −10,000 to 10,000 | the same |
| places of `--decimals` | 0 to 1,000 | wrong usage (status 64) |
| characters of a line that `host::receive_line` takes | 65,536 | the reply `host::failed("line too long")` |
| levels of nesting of a task, or of the goal of its search, in `ref run` | 50,000 | resource stop (status 5) |
| tasks that exist at one time in `run`, unless `--max-tasks` says another number | 1,000,000 | resource stop |
| open TCP connections, unless `--max-connections` says another number | 256 | *TCP*, below |
| memory, unless `--max-memory` says another number | four fifths of the machine's, or of the container's; for `mcp` 2,048 MiB if that is less | resource stop |

## Built-ins

The built-ins are the table of §1.8 of the specification, which gives each one's signature,
its answers and its conditions; the specification is the reference. In short:

| Built-in | Signature | Holds when |
| --- | --- | --- |
| `member(x, s)` | `−⋄α × +set(⋄α)` | `x` is an element of `s`; one answer per element, in the order `≺` |
| `int::add(a, b, c)`, `int::sub`, `int::mul` | `+int × +int × −int` | `c` is `a + b`, `a − b`, `a · b` |
| `int::div(a, b, q)`, `int::mod(a, b, r)` | `+int × +int × −int` | `b ≠ 0` and `q`, `r` are the quotient and remainder of floored division (`int::div(-7, 2, q)` gives `-4`, `int::mod(-7, 2, r)` gives `1`) |
| `rat::add(p, q, r)`, `rat::sub`, `rat::mul` | `+rat × +rat × −rat` | `r` is `p + q`, `p − q`, `p · q`, exactly |
| `rat::div(p, q, r)` | `+rat × +rat × −rat` | `q ≠ 0` and `r` is `p / q` |
| `rat::make(n, d, q)` | `+int × +int × −rat` | `d ≠ 0` and `q` is `n / d` (`rat::make(2, 4, q)` gives `1/2`; a negative `d` is allowed) |
| `rat::num(q, n)`, `rat::den(q, d)` | `+rat × −int` | `n / d` is `q` in lowest terms with `d > 0` (`rat::num(-1/2, n)` gives `-1`) |
| `rat::of_int(n, q)` | `+int × −rat` | `q` is `n` |
| `rat::floor(q, n)` | `+rat × −int` | `n` is the greatest integer `≤ q` (`rat::floor(-7/2, n)` gives `-4`) |
| `ord::lt(a, b)`, `ord::le`, `ord::eq`, `ord::ne` | `+⋄α × +⋄α` | `a ≺ b`, `a ⪯ b`, `a = b`, `a ≠ b` in the canonical order (§1.2): numeric on `int` and `rat`, by scalar values on `string` |
| `string::length(s, n)` | `+string × −int` | `n` is the number of Unicode scalar values of `s` |
| `string::concat(s, t, u)` | `+string × +string × −string` | `u` is `s` followed by `t` |
| `string::slice(s, i, n, t)` | `+string × +int × +int × −string` | `t` is the `n` scalar values of `s` from position `i` on, counted from 0, and they exist |
| `string::code(s, i, n)` | `+string × +int × −int` | `n` is the number of the scalar value at position `i` of `s`, counted from 0, and there is one; `textkit::codes` gives the numbers of a whole text |
| `string::of_code(n, s)` | `+int × −string` | `s` is the one scalar value whose number is `n`, and there is one |
| `string::of_int(n, s)`, `string::to_int(s, n)` | `+int × −string`, `+string × −int` | `s` is a decimal numeral of `n`: `of_int` writes the shortest one; `to_int` accepts an optional `-` and digits, leading zeros and `-0` included |
| `set::insert(x, s, t)` | `+⋄α × +set(⋄α) × −set(⋄α)` | `t` is `s` with `x` |
| `set::union(s, t, u)`, `set::inter`, `set::diff` | `+set(⋄α) × +set(⋄α) × −set(⋄α)` | `u` is `s ∪ t`, `s ∩ t`, `s ∖ t` |
| `set::card(s, n)` | `+set(⋄α) × −int` | `n` is the number of elements of `s` |
| `set::min(s, x)`, `set::max(s, x)` | `+set(⋄α) × −⋄α` | `s` is not empty and `x` is its least or greatest element |
| `set::to_list(s, l)` | `+set(⋄α) × −list(⋄α)` | `l` is the elements of `s` in the order `≺`; a fold over a set is written over `l` |

`⋄α` stands for any name-free type: one without channels, futures and unrestricted type
parameters in it. A call with no answer, such as
`int::div(1, 0, q)`, `string::code("ab", 2, n)` or `set::min({}, x)`, fails its branch of the
search, like a query that matches no clause; it is not an error (§3.4). A process meets
it as a failed `once` or the `else` of an `if`. A built-in with no `−` argument (the
`ord::` ones) is a **test**: it binds nothing and only keeps or drops its branch. Tests may
be used in the clauses of a predicate that `@gpu all` evaluates (§3.6); the other
built-ins may not.

Arithmetic never wraps around. A result that does not fit in the memory the run may use,
a huge integer or string, ends the run with a resource stop (status 5, `--max-memory`),
never with a wrong value.

A set value never changes. `streamlog run` makes the new set of `set::insert`, `set::union` and `set::diff` out of the old one all the same if nothing in the program reads
that again: neither the clause or the procedure, nor what a search comes back to, another task, a message or a kept relation. So a set that is built one element after the other
costs a search for the place and a move for each. If the old set is read again, the two share what they have in common: a set of up to 512 elements is copied, once; a larger one is cut into pieces of
some hundred elements at its first change, and from then on a change copies one of them. So it is, too, where a procedure passes its set to a predicate of the program that changes it, instead of asking the built-in itself.

## Operators and lists

Arithmetic, comparisons and lists have a notation in both syntaxes. It is syntax and
nothing more: the checker **elaborates** it into calls of the built-ins above before
anything runs, both machines run the program that results, and `streamlog fmt --expand`
prints that program. The specification does not mention the notation (§6, item 15;
Appendix C); the conformance cases O1–O24 (`conformance/notation/`) pin it down, and O25–O37
those of *Patterns and clause sets*.

### Arithmetic

| Written | Means |
| --- | --- |
| `a + b`, `a - b`, `a * b` | `int::add`, `int::sub`, `int::mul` at `int`; `rat::add`, `rat::sub`, `rat::mul` at `rat` |
| `-a` | `int::sub(0, a, …)` at `int`, `rat::sub(0, a, …)` at `rat` |
| `a / b` | `rat::div`, at `rat` only |
| `a div b`, `a mod b` | `int::div`, `int::mod`, at `int` only: floored |

The operands and the result of an operator have one type, `int` or `rat`, and the checker
finds it as it finds the type of a literal: `x + 1` is `int::add` if `x : int` and
`rat::add` if `x : rat`; `1 + 2` is `int::add`, because literals are read at `int` where
they can be (§2.7); `1 / 2` is `rat::div` and gives `1/2`. The types do not mix: `n + q`
with `n : int` and `q : rat` is refused, and the message names the conversion
`rat::of_int(n, r)`; `/` on integers is refused with a pointer to `div`, and `div` on
rationals with one to `/`.

Negation binds tightest, then `*`, `/`, `div` and `mod`, then `+` and `-`. The binary
operators associate to the left, so `1 - 2 - 3` is `-4`; parentheses group, `(2 + 3) * 4`.

**Signs.** Where a term may begin, `-` is a sign; after a complete operand it is the binary
minus. A sign before a numeral or a rational literal is part of the literal, even with a
space: `f(-3)` and `f(- 3)` are the same, `{-1, 2}` and `out⟨-1⟩` hold literals, and `x -3`,
`x-3` are `x - 3`. A sign before anything else is a negation: `-x`, `x - -y`.

`3/4` is one token, a literal (§1.2), and `3 / 4` a division with the same value; so
`x * 3/4` multiplies by three quarters. `x / 3/4` would read as `x / (3/4)`, against the left
associativity of `/`, and is refused: write `x / (3/4)` or `x / 3 / 4`.

### Comparisons

| Written | Means |
| --- | --- |
| `a < b`, `a =< b` or `a ≤ b` | `ord::lt(a, b)`, `ord::le(a, b)` |
| `a > b`, `a >= b` or `a ≥ b` | `ord::lt(b, a)`, `ord::le(b, a)` |
| `a == b`, `a \== b` or `a ≠ b` | `ord::eq(a, b)`, `ord::ne(a, b)` |

A comparison is a test in the canonical order `≺` (§1.2) at any name-free type: numbers,
strings, constants in the order of their declaration, constructor terms, sets. Its operands
must be ground, and comparisons do not chain: `a < b < c` is refused, `a < b . b < c` is
two tests. `==` is not `=`:

| | `a = b` | `a == b` |
| --- | --- | --- |
| Binds | yes: it unifies | never: it is a test |
| Operands | any terms, channels included | ground values of a name-free type |
| As an action of a process | yes | no: after `if` or `once` |

A comparison stands where a query stands: in the body of a `pred` clause, after `if` and
`once`, and in the query of an all form. In the formal syntax `<` is also the ASCII spelling
of a send, `c<t>`, and position alone tells the two apart: at the place of an action in a
process, `<` opens a send.

### Conditions of several atoms

The condition of an `if`, the query of a `once` and the query of an all form may be a
sequence of atoms: calls, comparisons and equations, separated by `.` in the formal syntax
and by `,` in the KL1-flavoured one. After `once` a sequence is in parentheses, since `.`
or `,` would otherwise continue the process.

```text
formal:  if x > 0 . x < 10 then … else …
         (s = all(y : edge(x, y) . y > 3)) . …
         once (x > 0 . p(x, y)) . out⟨y⟩ . 0
KL1:     if X > 0, X < 10 then … else …
         S = all(Y : edge(X, Y), Y > 3)
         once (X > 0, p(X, Y)), out ! Y
```

A variable that the sequence binds is seen by the *then* branch, by what follows `once`, or
by the template, as with a single query: the first answer for `if` and `once`, every answer
for an all form. A condition must leave ground every variable it binds, like every query:
`if x = y then …` with both unbound is refused with a message of its own, although the
same equation is an action that links the two.

### Where the calls go

Each expression becomes calls of built-ins, innermost first and left to right, each with a
fresh local bound by `∃`. Where they go depends on where the expression stands:

- **In a pure goal** (the body of a `pred` clause): directly before the atom.
  `q(x, y + 1)` becomes `(∃t:int) int::add(y, 1, t) . q(x, t)`.
- **Before an action without a query** (a send, a bind, a call, a spawn, an equation): in
  `once`s before the action. `out⟨x div y⟩` becomes `(∃t:int) once int::div(x, y, t) .
  out⟨t⟩`, so with `y = 0` the task fails, as the action itself would.
- **In a query position** (the condition of `if`, the query of `once` or of an all form):
  in the query. A query with calls in it, or with several atoms, becomes a call of a
  **generated predicate** whose body holds them. With `y = 0`, `if x div y > 0 then P else Q`
  runs `Q`, and `all(z : p(x div y, z))` is `{}`.

The exception: an expression in a query position that is **total** (its operators are `+`,
`-`, `*` and negation only) and whose operands are **ground before the form** moves into a
`once` before the form, since it has exactly one answer. So `if x + 1 < y then …` needs no
generated predicate, and `tabled all(y : path(n + 1, y))` keeps `path`. `(x div y) + 1` is
not total and stays in the query; so does `w + 1` in `all(z : edge(x, w) . p(w + 1, z))`,
where the query binds `w`. A single call or comparison with plain terms is the query itself:
`if x < y then …` is `if ord::lt(x, y) then …`.

A generated predicate is an ordinary `pred`, named `<clause>_if<n>`, `<clause>_once<n>` or
`<clause>_all<n>` after the procedure it comes from (`main` for the initial process),
numbered in textual order, with a suffix `_1`, `_2`, … where the program already uses the
name. Its parameters are the free variables of the sequence, in the order they first
appear: `+` for a variable that is ground before the form, `−` for any other. A sequence
without variables, such as `if 1 div 0 > 0`, gets one input of type `int` that it does not
use, and is called with `0`, since a predicate has at least one parameter (§1.6; O41). For `tabled
all` and `@gpu all` every parameter is first tried as `−`, and the `+` modes are used only
if the clause is ill-moded that way: with `path : −int × −int`,
`tabled all(y : path(x, y) . y > 3)` generates `−int × −int`, which is eligible, and the
ground `x` selects the rows. A generated predicate that still has an input is not
eligible (§3.6), and the message names the query it stands for. One that calls a built-in
with an output (`/`, `div` or `mod` kept in the query) is eligible by v0.12 when the
built-in computes between base types, since a generated predicate is never recursive:
`@gpu all(y : path(x, y) . y mod 2 == 0)` runs on both machines and every device. A condition that mentions a type parameter
only in an ascription is refused with a message of its own: bind a variable of that type
before the form and use it there.

An operand must be ground where the calls of its expression stand; otherwise the program is
refused and the message names the expression, not the generated call. An expression has no
place in a clause head, a set value, a table row, the template or the destination of an
all form, or a type; each is a parse error that says so.

### Lists

The prelude type `list(α)` (§1.9) has a notation of its own, which needs no types:

| Written | Means |
| --- | --- |
| `[]` | `nil` |
| `[a, b, c]` | `cons(a, cons(b, cons(c, nil)))` |
| `[h \| t]` | `cons(h, t)` |
| `[a, b \| t]` | `cons(a, cons(b, t))` |

`|` inside brackets is unambiguous; outside them it is still parallel composition. An
element may be an expression, `[x + 1 | t]`, whose calls go where those of any argument go.
`([] : list(int))` determines an instance, as `(nil : list(int))` does. Input lines may use
the notation (`inl?[1,2,3]`); a value that is shown has the constructor form everywhere
(§1.2; *Values*), `outl!cons(1,cons(2,cons(3,nil)))`.

### Printing

`streamlog fmt` prints the program as written, with its operators, conditions, lists,
patterns and clause sets; what it prints reads back to the same program. Since 0.3.16 it
keeps the file's comments too, `% events:` and `% input:` lines included, in either syntax:
each comment stands before the item that followed it in the source, the comments before
the first token come first, and those after the last item come last. A comment inside an
item, or after it on its line, moves to before the next item; blank lines are not kept.
Comments are kept as written, also by `--ascii`, which spells only the program in ASCII.
`streamlog fmt
--expand`, with `--formal`, `--ascii` or `--kl1`, prints the program that runs: the built-in
calls, the generated predicates, lists as `cons` and `nil`, and the equations and chains of
`if` that patterns and clause sets stand for (*Patterns and clause sets*).

## Patterns and clause sets

Clause heads may take their arguments apart, and a procedure may have several clauses, tried
in order. Like the operators, this is notation: the front end translates it into the
language of the specification before anything is checked, `streamlog fmt` prints the clauses
as written, and `streamlog fmt --expand` prints what they mean. The specification leaves it
to the concrete syntax (§6, item 15) and records in Appendix C what the translation has to
respect; the conformance cases O25–O37 (`conformance/notation/`) pin it down.

### Patterns

An argument of a clause head is a **pattern**: a term without operators, made of variables,
`_`, literals, constants, constructors, lists and set values.

```kl1
:- ext out : ch(list(int)).
:- pred app(+list(int), +list(int), -list(int)).
app([], M, M).
app([H | T], M, [H | U]) :- app(T, M, U).
main :- once app([1, 2], [3], R), out ! R.
```

A pattern stands for an equation at the front of the body. A position that holds a
variable which occurs nowhere else in the head keeps it as the parameter; every other
position gets a parameter of its own, printed `y1`, `y2`, … after its position (`Y1` in the
KL1-flavoured syntax), and the equation `yᵢ = π`. The second clause above is

```text
app(y1, m, y3) :- (∃h:int) (∃t:list(int)) (∃u:list(int))
    (y1 = cons(h,t)) . (y3 = cons(h,u)) . app(t, m, u) . (y3 = cons(h,u)) . 0
```

- **Inputs first.** The equations of the `+` positions come first, then those of the `−`
  positions, each in the order of the positions. An input that does not match fails the
  clause at once, before anything else is tried.
- **An output equation is repeated at the end** when the input equations leave some of its
  variables unbound, as `u` above. It changes no answer, since it holds once the first one
  has; it is there because an output must be ground where the body ends (§2), and the mode
  rules do not follow a variable through an earlier equation. On the parallel runtime it
  costs nothing: an equation that has held in a body holds for good there, so the second one is
  left out, and the last call of `app` is a last call (since `1.0.0-beta.6`). When every variable of an
  output pattern occurs in an input pattern, as in `app([], M, M)`, the pattern is ground
  at its equation and is not repeated. The first equation is what makes a bound output fail
  at once: `if gen([2]) then … else …` takes *else* without running `gen`'s search (O26).
- **A variable twice in a head** is a test of equality: `same(x, x)` holds when its two
  arguments are equal, and `sum(A, A, mul(num(2), A))` applies when both are the same term.
- **Literals are compared by value**: integers with a sign (`-1`), rationals (`1/2`, and
  `2/2`, which is `1`), strings.
- **Set values** may be patterns when they are values: `{1, 2}` matches the set `{1, 2}`. A
  set with a variable in it is refused: a set has no order to take it apart by (§1.3).
- **No operators**: `p([x + 1 | t])` is refused (O22, O29); write a variable and compute
  the value in the body.
- **Answers keep their order.** The clauses of a pure predicate are tried in textual order,
  with or without patterns.
- **GPU eligibility** (§3.6) judges the equations like any others: a constant or a variable
  in the head keeps a predicate function-free, a constructor does not, and the message
  names the pattern of the head (O30).

A pure clause has no guard: a pure goal has no `if` and needs no commit, so a test goes at
the front of its body.

### The anonymous variable

`_` is a variable that nothing else can name: each occurrence is a variable of its own,
bound by `∃` at the front of its clause, with its type inferred as for the implicit
variables of the KL1-flavoured syntax. It stands where any value will do: in a head
(`len([_ | T], N)`), in a guard, as an argument (`wait(F, _)`, `inp(_)`). It cannot be
bound by `∃` or `exists`, and a `_` at an output or promise parameter is refused, since
nothing could bind it (O28). The printers print it as `_`; `fmt --expand` gives each
occurrence a number of its own, `_4`, with its binder.

A name that starts with `_`, such as `_Rest`, is an ordinary variable.

### Clause sets

A procedure may have several clauses: a **clause set**. The first clause, in textual order,
whose patterns match the arguments and whose guard has an answer is taken; the guard's
first answer binds its variables for the body, and nothing is tried after that (the clause
commits, as the branches of `if` do).

```kl1
:- data reply = paid(int) | refused(int).
:- data request = deposit(int) | withdraw(int, ch(reply)) | close.
:- ext out : ch(reply).
:- proc account(+ch(request), +int).
account(In, B) :- In ? R, serve(R, In, B).
:- proc serve(+request, +ch(request), +int).
serve(deposit(N), In, B) :- account(In, B + N).
serve(withdraw(N, C), In, B) :- N =< B | C ! paid(B - N), account(In, B - N).
serve(withdraw(_, C), In, B) :- C ! refused(B), account(In, B).
serve(close, _, _).
main :- new Bank : ch(request, 2), spawn account(Bank, 50), new R : ch(reply, 1),
    Bank ! withdraw(30, R), R ? A, out ! A, Bank ! withdraw(30, R), R ? B, out ! B,
    Bank ! close.
```

- **Patterns** stand only at the `+` value parameters of a procedure; its outputs and
  promises are bound by its body (O35).
- **A guard** is a condition, as after `if`: calls of pure predicates and built-ins,
  comparisons and equations, separated by `.` in the formal syntax and by `,` in the
  KL1-flavoured one, and ended by `|`. In the formal syntax its new variables are bound by
  `(∃x:τ)` before it, `show(rect(w, h)) :- (∃d:int) bigger(w, h, d) | out⟨d⟩ . 0`; in the
  KL1-flavoured syntax they are implicit.
- **The translation** is one clause whose body is a chain of `if`s, with the parameters
  shared by all clauses: `if <equations and guard of clause 1> then <body 1> else if … else
  <equations of the last clause> . <body n>`. Each condition is a query, and becomes a
  generated predicate `q_if1`, `q_if2`, … as in *Where the calls go*. The last clause has no
  `if`: its equations are actions, and its body follows them.
- **Every value is covered.** The last branch has no *else*, and could not have one: a
  branch that fails would still have to type-check, using every promise and grounding every
  output, which no body can do at a parameter of type `α` (N42). So the checker proves that
  the clauses cover every value of the parameters, and refuses a clause set that does not,
  naming a call that no clause applies to: `q(ping, _)` (O33). A clause with a guard, or
  with a variable twice in its head, covers nothing in this proof, since whether it applies
  depends on more than the form of the arguments; so the last clause has no guard, and a
  clause set over numbers or strings ends with a clause that takes every value. So does one
  over an **open type** of a library module, `host::reply` (*The standard library*): the module
  may add cases, and a program accepted today must not depend on having seen them all (O43).
- **Every clause can apply.** A clause whose values the earlier clauses all take is refused
  (O34). The values are compared, not their spellings: at `rat`, `q(2/2)` after `q(1)` can
  never apply. In the formal syntax an identifier in a head is a variable unless a constant
  of that spelling is declared, so a misspelt constant matches everything; the message then
  says so: `` `png` in clause 1 is a variable, since no constant of that spelling is
  declared ``.
- **The clauses of a procedure stand together**, one after another, since their order is
  their meaning (O37).
- **Each clause is typed on its own**, as each branch of an `if` is, and an error in one is
  reported against the clause as written: `clause 2 of q: the promise parameter R is never
  bound or passed on` (O36). Heads are linear where linearity matters: a variable twice in
  a head is refused when one of its positions is a promise parameter, or, in a procedure,
  an output parameter.

### The guard bar

At the start of a procedure body, a guard and an action can begin alike: in the formal
syntax `x < y | …` is a guard, and `x<y> . …` the ASCII spelling of a send. The parser
therefore looks ahead, before it reads a clause body, for a `|` at bracket depth zero
(outside `( )`, `[ ]`, `{ }` and `⟨ ⟩`) before the clause ends: at the next `.` in the
KL1-flavoured syntax, and in the formal syntax, whose conditions use `.` between atoms, at
the next `:-` or the start of the next declaration or initial process. If it finds one, and
what comes before it reads as a condition, that is the guard (O31-bar). A body never has a
`|` of its own, since a procedure body is sequential (§1.6); one that has is read as a body,
and the checker says so.

### Warnings

`streamlog check` warns about a named variable that occurs only once in its clause, in
either syntax:

```text
prog.kl1:7:14: warning: `Z` occurs only once in its clause; write `_` if nothing else needs it, or check its spelling
```

A variable used once is usually a misspelling of one used elsewhere, or a value nobody
needs; `_` says the second, and a name that starts with `_` is not warned about. In the
formal syntax the same count catches a misspelt constant in a pure head, which the
coverage proof catches only for procedures. Warnings go to standard error and do not change
the status: a program with warnings is accepted. Only `check` prints them; `run`, `ref run`
and `test` do not.

## Included files

A program may be written in several files. An `include` line names another file, or a
module of the standard library (next section):

| KL1-flavoured | Formal | Means |
| --- | --- | --- |
| `:- include("shapes.kl1").` | `include "shapes.kl1"` | a file, relative to the directory of the file that includes it |
| `:- include(listkit).` | `include listkit` | a module of the standard library |

**The program** is the items of the file the command is given, the *root*, and of every
file it includes, transitively. Each file is read once, by its canonical path: a file
included twice, or a cycle of includes, is read once, and an include line that leads back
to the root reads nothing. Each file is in the syntax its name says, so a `.kl1` file may
include a `.sl` file and the other way round. Include lines may stand anywhere between
items. `include` is a reserved word.

**Rules.** The checker refuses a program that breaks one, with the file and line:

- every name is declared once, in one file: a data type, constructor, environment channel,
  table, predicate or procedure declared in two files is refused at the second
  declaration, and the message names the first (O39). A clash with a module of the library
  is reported at the program's own declaration;
- the clauses of a predicate or procedure stand in the file that declares it, since their
  order is their meaning and the order of files has none (O39-clauses). The rows of a
  table stand with its declaration anyway, in both syntaxes;
- the initial process stands in the root file (O39-main);
- a file that cannot be read is reported at its include line (O39-missing).

A declaration may use the names of any file of the program, wherever they are declared:
types, constructors and predicates are resolved over the whole program, so the files may
refer to each other in both directions (O38).

The conformance cases O38–O40 (`conformance/notation/`, with the files they include in
`notation/include/`) pin this section and the next down.

**Messages** name the file: `shapes.kl1:4:1: …` for a parse error or a broken rule,
`shapes.kl1: clause 1 of area: …` for the checker's messages about a declaration of an
included file, `<listkit>:…` for a module of the library.

**The commands.** Every command takes the root file. `streamlog fmt` prints that file, with
its include lines and only what it declares itself. `fmt --expand` prints the whole program
as one file, expanded, in a fixed order: the files in the order they were read (the root
first, then each file the first time an include line reaches it, depth first), and within
that, the printer's order (data types, environment channels, then tables, predicates and
procedures, then the initial process). Its output is therefore the same on every run.
`streamlog test` reads its `% events:` and `% input:` lines from the root file, and a file
without an initial process, which can only be included, is skipped (`skip … (no initial
process: a file to include)`) and checked as part of the files that include it.

**Names one syntax cannot spell.** A file is printed in the other syntax by `fmt --kl1` or
`--formal`. The KL1-flavoured syntax reads a name that starts with an upper-case letter or
`_` as a variable, so a symbol named so in a formal file (`Red`) cannot be written in it.
`fmt --kl1` refuses a program in which any file declares such a name, with the name and the
reason, even when it prints only the root, since the root may use the name. The formal
syntax spells every KL1 name, and keeps the capitalised names of KL1 variables. Including
needs no printing: each file is read in its own syntax, so a KL1 file may include a formal
file that declares `Red`; it cannot name `Red` itself, since there `Red` is a variable.

**In a host.** `Program::from_file` of the crate `streamlog-host` ([Embedding](#embedding)) resolves the include lines of a
file; `Program::from_text` takes a text without a file, which may include modules of the library and no files.

## Tables read from files

A table may read its rows from a file when the program is loaded. The declaration names
the file after the rows written, if any:

| KL1-flavoured | Formal |
| --- | --- |
| `:- table edge(-node, -node) from "edges.tsv".` | `table edge : −node × −node from "edges.tsv"` |
| `:- table edge(-node, -node) = {(a, b)} from "edges.tsv".` | `table edge : −node × −node rows (a,b) from "edges.tsv"` |
| `:- table t(…) from "t.txt" format "jsonl" encoding "utf-16le".` | `table t : … from "t.txt" format "jsonl" encoding "utf-16le"` |

The path is relative to the directory of the file that declares the table, as an include
line's is. The rows of the file and the rows written are one set (§1.6): duplicates are
one row, and the order of the rows carries no meaning. A table read from a file is a table
like any other: it may be queried, joined, evaluated by `@gpu all` and indexed, and the
checker treats its rows as if they were written. `from`, `format` and `encoding` mean this
only before a string, so they remain ordinary identifiers elsewhere.

**When the file is read.** When the program is loaded, by every command alike (`check`,
`run`, `ref run`, `query`, `test`, `fmt`, the workspace server), so the program means the
same under each. A changed file is a changed program; nothing watches it while a program
runs. A program given as text without a file (`load_formal`, `load_kl1`) cannot read one,
and says so at the declaration.

**Columns.** A file holds values of the base types and constants of data types: each
column of the table is `int`, `rat`, `string` or a data type without type arguments. A
table read from a file with a column of another type (sets, channels, data types with
arguments, type parameters) is refused at its declaration.

### Formats

The file's extension decides the format; `format "…"` in the declaration overrides it.

| Extension | `format` | The file |
| --- | --- | --- |
| `.tsv`, `.tab` | `"tsv"` | one row per line, its cells separated by tabs |
| `.json` | `"json"` | one JSON array of rows, each row an array of cells: `[["a", "b"], ["b", "c"]]` |
| `.jsonl`, `.ndjson` | `"jsonl"` | JSON Lines: one row per line, an array of cells: `["a", "b"]` |

The names are read in any case (`.TSV`), and `format` takes each extension without its full
stop, so `"tab"` is `"tsv"` and `"ndjson"` is `"jsonl"`. A file with another extension needs
`format`.

**Tab-separated.** A line ends at LF or CR LF. An empty line, and a line that starts with
`#`, is no row. Every row has as many cells as the table has columns. A cell is read at
the type of its column:

| Column | Cell | Examples |
| --- | --- | --- |
| `int` | a decimal numeral, with `-` in front if negative, of any size; or a decimal whose value is whole | `42`, `-7`, `123456789012345678901234567890`, `12.0`, `1e3` |
| `rat` | a numeral, a rational literal `n/d` with `d` not zero (§1.2), or a decimal | `3`, `-7/2`, `12.50`, `-0.001`, `1.5e3` |
| `string` | the text itself, with `\t`, `\n`, `\r`, `\\` and `\#` for a tab, a line break, a carriage return, a backslash and a number sign; any other backslash is an error | `tab\there` |
| a data type | the name of one of its constants, qualified if it has a namespace | `red`, `geo::north` |

A first cell that starts with `#` is written `\#`, since the line would read as a comment. One
row cannot be written tab-separated: the empty string as its only cell, which reads as an empty
line. JSON and JSON Lines hold it.

**Decimals are read exactly.** A decimal is written as a JSON number is, `-? digits
(. digits)? ([eE] [+-]? digits)?`, in both formats (in a tab-separated file with leading
zeros, unlike a numeral of a program; `.5`, `5.` and `+5` are not decimals). Its value is the rational it denotes,
not a floating-point approximation: `12.50` is 25/2, `0.1` is 1/10, `1.5e3` is 1500, and
`0.1 + 0.2 = 0.3` holds of the values read. A fixed-point decimal is such a rational, so
`rat` holds every one of them. At an `int` column a decimal is accepted only if its
value is whole (`12.0`, `1.2e1`). An exponent beyond ±10,000 is refused, so that a few
bytes of a file cannot ask for a number of unbounded size; a long numeral written out
in full is read whatever its length. In the program the values are shown as every
rational is, `25/2` (§1.2).

**JSON and JSON Lines** (RFC 8259). A cell of an `int` column is a JSON number whose value
is whole, of any size. A cell of a `rat` column is a JSON number, read exactly as above,
or, for a rational without a finite decimal expansion, the object `{"rat": "1/3"}` (as
`--write` writes it since 0.3.13) or the string `"1/3"` (as it wrote it before). A cell of
a `string` column is a JSON string, with its escapes; a surrogate
pair `\ud83d\ude00` is one character, and a surrogate without its partner is an error. A
cell of a data-type column is a JSON string naming a constant. `null`, `true`, `false`,
arrays and other objects are no cells. An object with the same member twice is an error, since
readers of JSON differ on which of the two counts. In JSON Lines a line of white space only is no
row. Arrays and objects nest at most 1,000 levels deep, so a file cannot exhaust the
stack.

### Encodings

A string is a sequence of Unicode scalar values (§1.2), and has no encoding; a file does.
The file is decoded first, and its cells are read from the text:

| The file starts with | It is read as |
| --- | --- |
| `EF BB BF` | UTF-8 |
| `FF FE 00 00` | UTF-32LE |
| `00 00 FE FF` | UTF-32BE |
| `FF FE` | UTF-16LE |
| `FE FF` | UTF-16BE |
| none of these | the declaration's `encoding "…"`, else UTF-8 |

The byte order mark is not part of the text. The names an `encoding` may give are
`utf-8` (also `utf8`), `utf-16le`, `utf-16be`, `utf-32le` and `utf-32be`, in any case; there are no
others. A byte order mark that contradicts the declared encoding is an error. The
encoding is never guessed from the content: a UTF-16 file without a mark and without a
declaration is read as UTF-8, and its zero bytes become characters of its cells (and, in
practice, an error about them).

**No replacement.** Bytes that are no scalar value in their encoding stop the check: a
byte that begins no UTF-8 character, a file that ends inside one, a UTF-16 surrogate
without its partner, a UTF-32 unit above U+10FFFF or in the surrogate range, a file whose
length is no whole number of units. The character U+FFFD is never put in their place,
since a string read must be the string written.

### Messages

A file that cannot be read, a format or encoding that is not known, and a column type a
file cannot hold are reported at the declaration:

```text
reach.sl:4:48: cannot read the table file `data/edges.tsv`: No such file or directory (os error 2)
reach.sl:4:48: `latin1` is no encoding of a table file; the encodings are utf-8, utf-16le, utf-16be, utf-32le, utf-32be
```

Everything about the content is reported in the data file, at the line and the column of
the cell, counted in characters (scalar values), with the byte offset for an encoding
error:

```text
data/edges.tsv:2:4: the byte 0xFF begins no UTF-8 character (byte 7)
data/edges.tsv:2:1: this row has 1 cell(s) separated by tabs, and the table has 2 column(s)
data/edges.tsv:2:3: `red` is not a constant of the data type node, the type of this column of `edge`
data/edges.json:1:20: this cell is the number `4`, and its column wants a JSON string naming a constant
```

**Printing.** `streamlog fmt` prints such a table as it is declared, with its written rows
and its `from`, `format` and `encoding`, not with the rows of the file, in both syntaxes:
the printed program reads the file again when it is loaded.

## The standard library

Five modules, written in StreamLog (KL1-flavoured) over the prelude, with their source in
`crates/streamlog-syntax/lib/` of the repository and compiled into the binary, so `include listkit` needs no
installation. Each declares its names in a namespace of its own, `listkit::`, `mapkit::`,
`numkit::`, `textkit::` and `host::` (whose two environment channels, `host_out` and `host_in`, carry
the module's name as a prefix instead: a channel name is never qualified, §1.1), so a
program that includes a module keeps its own names: its own `append`
does not clash with `listkit::append` (O40-own). A program that declares a name of a module
it includes is refused (O40-clash), and an unknown module is refused with the list of
modules (O40-module). The tests in `lib/tests` hold each module to the answers below on
both machines (`streamlog test lib/tests`).

StreamLog has no higher-order predicates, so there is no `map`, `filter` or `fold`: each
fold is a predicate of its own, as `sum` is. A mode is fixed per predicate (§1.6), so a
predicate that Prolog runs both ways is two here (`append` and `split`). Names are for
integers; their versions for rationals begin with `rat_`. `''a` is a name-free type
(§1.9): those predicates compare in the canonical order `≺` (§1.2).

**Which predicates enumerate.** `listkit::elem`, `listkit::select`,
`listkit::permutation`, `listkit::split`, `numkit::between`, `textkit::find`, and `mapkit::get` on a set
with two pairs for one key: each has one answer per solution, in the order given, so
`once` takes the first, `if` tries them in turn and `all` collects them. Every other
predicate has at most one answer for given inputs, and fails where the table says.

**What is promised** (§1.1 of the specification, *Library modules*; since 0.4.13). The tables
below list the *public names*. A program that includes a module

- uses only its public names: the predicates that a module has for itself are refused (O42-helper);
- declares nothing in its namespace (O42-declares), while the namespace of a module that it does not
  include is as free as any other (O42), so a new module takes no name from any program;
- does not use the module's channels itself (O42-channel). They are `host_out` and `host_in`, no module
  gets another one, and what passes on them is seen in the trace, in records and in tests.

For given inputs a public predicate keeps the sequence of its answers, and its search ends (below);
its clauses may change. No public predicate can be asked by `tabled all` today, since each has a type
parameter or an input that is no relation (§3.6). A public name can be added later and is never taken
back. No module includes another.

A public type may keep its constructors to the module. `host::message` and `host::order` do: they are
what the ends that a program holds carry, and a program writes `snd(host::message)` in its signatures
and cannot build or take apart a message (O42-constructor). Both hold ends of channels, so they are not
name-free (§1.2): no comparison, no set and no trace ever shows their order or how they are written.
`host::link` and `host::reply` are public with their constructors.

A public type with its constructors is **open** or **closed**, and `host::reply` is the one open type.
A later version may add cases to an open type: at its end, with the cases before them unchanged, so
that their order `≺`, the way they are written and what programs do with them stay, and only such that
the type stays name-free and external if it is, as well as every other property on which the
GPU-eligibility of a public predicate rests (§1.1, *Open and closed public types*). So a clause set over an open type ends with a clause
that has a variable in its place, even if all of today's cases stand before it (O43, O43-closed). A
predicate needs no such clause: a call that no clause matches fails, and `if` has its *else*. A closed
type stays as it is. `host::link` is closed, since the reason in `host::no_link(why)` is a
`host::reply`. An open type may be closed later, and the clause for further cases then stays
accepted; a closed one is never opened. `host::opened` is a case that the module keeps to itself: no
program ever receives it. `std::error` and `std::outcome` are closed for good.

**Every search ends**, for all inputs and whatever stands at the outputs, because a measure of the
inputs falls at each recursive call and each clause body makes finitely many calls:

| Measure | Predicates |
| --- | --- |
| the length of the list (of either, for two) | `length`, `append`, `reverse`, `nth`, `last`, `take`, `drop`, `elem`, `select`, `split`, `zip`, `concat`, `sum`, `rat_sum`, `to_set`, `max`, `min`; `of_list`, `put_all` |
| the length of the list: `select` hands on one element less, after finitely many answers | `permutation` |
| the length of the list: each half of two elements or more is shorter; then the sum of both lengths while they are merged | `msort` |
| the number of pairs of the map, listed once in their order | `has`, `put`, `del`, `keys`, `values` |
| `h − l`, while `l ≤ h` | `between`, `numlist` |
| the second number, which is never negative: `x mod y < y` | `gcd`, and `lcm`, which asks it once |
| the exponent: `e div 2 < e` for `e > 0` | `pow` |
| the guess, a positive integer that falls until it is the root | `isqrt` |
| the number of characters (for a search, of positions) still to be looked at: each half of more than 32 is smaller, and a piece of 32 is walked to its end | `codes`, `find`, `contains`, `cut`, `lines`, `words`, `trim`, `replace`, and `split` of `textkit` |
| the number of texts: each half of two or more is smaller | `join`, `of_codes`, and `concat` of `textkit` |
| none needed: no recursion | `get`, `abs`, `rat_abs`, `sign`, `rat_sign`, `min` and `max` of `numkit`, `divides`, `even`, `odd`, `rat_ceiling`, `starts_with`, `ends_with` |

**listkit**: lists. Indices count from 0, as in `string::code`.

| Predicate | Answer |
| --- | --- |
| `length(+list('a), −int)` | the number of elements |
| `append(+list('a), +list('a), −list('a))` | the first list followed by the second |
| `reverse(+list('a), −list('a))` | the list in reverse order |
| `nth(+int, +list('a), −'a)` | the element at that index; fails past the end and for a negative index |
| `last(+list('a), −'a)` | the last element; fails on `[]` |
| `take(+int, +list('a), −list('a))` | the first `n` elements: all of them when `n` is at least the length, none when `n ≤ 0` |
| `drop(+int, +list('a), −list('a))` | the list without its first `n` elements: `[]` when `n` is at least the length, the list when `n ≤ 0` |
| `elem(−'a, +list('a))` | enumerates the elements, from the first (`member` is the built-in for sets) |
| `select(−'a, +list('a), −list('a))` | enumerates each element with the rest of the list, from the first |
| `permutation(+list('a), −list('a))` | enumerates the permutations, the list itself first |
| `split(−list('a), −list('a), +list('a))` | enumerates the ways to split the list into a prefix and a suffix, the empty prefix first |
| `zip(+list('a), +list('b), −list(pair('a, 'b)))` | the pairs of corresponding elements; **fails** when the lengths differ |
| `concat(+list(list('a)), −list('a))` | the lists one after the other |
| `sum(+list(int), −int)`, `rat_sum(+list(rat), −rat)` | the sum; `0` for `[]` |
| `msort(+list(''a), −list(''a))` | sorted in the order `≺`, duplicates kept (merge sort) |
| `to_set(+list(''a), −set(''a))` | the set of the elements |
| `max(+list(''a), −''a)`, `min` | the greatest, least element in the order `≺`; fail on `[]` |

**mapkit**: finite maps. A map is a set of pairs, `set(pair(''k, ''v))`, with one pair per
key; `{}` is the empty map, and every predicate that builds a map keeps one pair per key.
A lookup walks the set, so it costs the size of the map; an indexed lookup would be a
built-in, which is the specification's matter.

| Predicate | Answer |
| --- | --- |
| `get(+''k, +map, −''v)` | the value of the key; fails when it is absent. For a set with two pairs for one key, which no predicate here builds, it enumerates both values, the least first, so `once` takes the least |
| `has(+''k, +map)` | the key has a value |
| `put(+''k, +''v, +map, −map)` | the map with that value for the key: **replaces** the key's pairs |
| `del(+''k, +map, −map)` | the map without the key's pairs; the map itself when the key is absent |
| `keys(+map, −set(''k))` | the set of keys |
| `values(+map, −list(''v))` | the values in the order `≺` of their keys; a value of two keys is there twice |
| `of_list(+list(pair(''k, ''v)), −map)` | the map of the pairs; a **later** pair of a key replaces an earlier one |
| `put_all(+list(pair(''k, ''v)), +map, −map)` | the map with each pair put in, from the first |

**numkit**: numbers.

| Predicate | Answer |
| --- | --- |
| `between(+int, +int, −int)` | enumerates the integers from the first to the second, ascending; none when the first is greater |
| `numlist(+int, +int, −list(int))` | the list of those integers; `[]` when the first is greater |
| `abs(+int, −int)`, `rat_abs(+rat, −rat)` | the absolute value |
| `sign(+int, −int)`, `rat_sign(+rat, −int)` | `-1`, `0` or `1` |
| `min(+''a, +''a, −''a)`, `max` | the lesser, greater of two values in the order `≺`, at any name-free type |
| `gcd(+int, +int, −int)` | the greatest common divisor, never negative: `gcd(-12, 18)` is `6`, **`gcd(0, 0)` is `0`** |
| `lcm(+int, +int, −int)` | the least common multiple, never negative; `0` when an argument is `0` |
| `pow(+int, +int, −int)` | `b` to the power `e` by repeated squaring; **`pow(0, 0)` is `1`**; **fails** for a negative exponent |
| `isqrt(+int, −int)` | the greatest `r` with `r · r ≤ n` (Newton's method); fails for a negative `n` |
| `divides(+int, +int)` | **`divides(d, n)`**: `d` divides `n`, that is `n` is `d` times an integer; `divides(0, n)` holds only for `n = 0` |
| `even(+int)`, `odd(+int)` | `n` is even, odd; for negative numbers too |
| `rat_ceiling(+rat, −int)` | the least integer `≥ q` (`rat::floor` is the built-in for the other side) |

**textkit** (1.0.0-beta.2): text. A position counts characters (Unicode scalar values) from 0, as in
`string::slice`. A blank is one of the characters 9 to 13 (tab, line feed, vertical tab, form feed, carriage
return) and 32 (space), and no other. Nothing is said about letters, upper case or alphabets. The
built-ins `string::code`, `string::slice` and `string::length` find a position in a text of any length at once (until
`1.0.0-beta.16` they counted from the front at each call, so a walk along a long text took time with the square of its
length). For a walk of your own take them, or the list of `codes`.

| Predicate | Answer |
| --- | --- |
| `codes(+string, −list(int))` | the numbers of the characters, in order |
| `of_codes(+list(int), −string)` | the text of the characters with these numbers; fails when one is the number of none |
| `concat(+list(string), −string)` | the texts one after the other; `""` for `[]` |
| `join(+list(string), +string, −string)` | the texts with the second argument between them; `""` for `[]` |
| `find(+string, +string, −int)` | **`find(t, p, i)`** enumerates the positions at which `p` stands in `t`, from the first, overlapping ones too: `1` and `3` for `"ana"` in `"banana"`. `""` stands at every position, the end included |
| `contains(+string, +string)` | **`contains(t, p)`**: `p` stands somewhere in `t` |
| `starts_with(+string, +string)`, `ends_with` | the first argument begins, ends with the second |
| `cut(+string, +string, −string, −string)` | **`cut(t, p, a, b)`**: the text before the first `p` and the text after it; fails when `p` does not stand in `t` |
| `split(+string, +string, −list(string))` | the pieces between the occurrences of the second argument, which are taken from the left without overlap: `["a", "", "b"]` for `"a,,b"` at `","`, and the whole text as the one piece when there is none, `""` included; **fails** at `""` |
| `replace(+string, +string, +string, −string)` | **`replace(t, p, r, u)`**: `t` with every `p` replaced by `r`, taken as by `split`; **fails** for `p = ""` |
| `lines(+string, −list(string))` | the lines without their ends, a line feed or a carriage return with a line feed; what follows the last end is a line unless it is `""`, so `[]` for `""` |
| `words(+string, −list(string))` | the longest pieces without a blank |
| `trim(+string, −string)` | the text without the blanks at its beginning and its end |

**host** (0.3.14): the services of the host, for programs run by `streamlog run` and
`streamlog ref run` (*Services of the host*, below). `K` is the server's channel, of type
`snd(host::message)`; start the server once and pass `K` to every task that asks.

| Procedure | Does |
| --- | --- |
| `start(−snd(host::message))` | creates the server's channel and spawns the server, which ends when no task holds the channel any more |
| `now(+K, −int)` | the time in milliseconds since 1970-01-01 00:00 UTC |
| `after(+K, +int, prom(int))` | a timer: binds the promise, to the time it fired, at least the given milliseconds later; spawn it to race it against something else |
| `random(+K, +int, −int)` | a random integer `x` with `0 ≤ x < n`, for `n > 0` |
| `args(+K, −list(string))` | the arguments given after `--` on the command line; the tool reads none of them, `--help` and `--max-memory` included |
| `env(+K, +string, −host::reply)` | the environment variable: `host::text(v)`, `host::unset`, or `host::failed("not allowed")` without `--allow-env` |
| `alarm(+K, +int, +string, prom(host::reply))` | a timer with a name: binds the promise to `host::fired(t)` at least the given milliseconds later, or to `host::cancelled` as soon as it is cancelled (0.3.20) |
| `cancel(+K, +string)` | cancels every timer of that name that has not fired; a name with none is no error, and a timer that is set later stands: the task of an `alarm` may begin after the work is done, if the machine has much to do, and who waits for its word then waits until it fires |
| `read_file(+K, +string, −host::reply)` | the text of a file: `host::text(s)`, or `host::failed(why)` (0.3.15) |
| `write_file(+K, +string, +string, −host::reply)` | replaces a file's text, creating the file: `host::done`, or `host::failed(why)` |
| `append_file(+K, +string, +string, −host::reply)` | adds text at the end of a file, creating it: `host::done`, or `host::failed(why)` |
| `list_dir(+K, +string, −host::reply)` | the names in a directory, sorted: `host::strings(names)`, or `host::failed(why)` |
| `listen(+K, +string, −host::link)` | a listener on an address, `"127.0.0.1:7000"` (*TCP*, below; 0.4.4) |
| `connect(+K, +string, +int, −host::link)` | a connection to an address, within so many milliseconds |
| `accept(+L, +int, −host::link)` | the next connection that reaches a listener |
| `receive(+C, +int, −host::reply)` | text from the other side, as much as has come: `host::text(s)`, `host::ended`, `host::late`, or `host::failed(why)` |
| `receive_line(+C, +int, −host::reply)` | the next line, without its line end; replies as `receive` |
| `send(+C, +string, +int, −host::reply)`, `send_line` | text to the other side, `send_line` with a line end after it: `host::done`, `host::late`, or `host::failed(why)` |
| `finish(+C, −host::reply)` | tells the other side that nothing more comes; receiving goes on. Another `finish` is `host::done` as well, and a `send` after it `"connection lost"` |

## Queries

`streamlog query <file> <query>` asks a program a pure query and prints its answers, as a
Prolog system answers at its prompt. The tool drives the search; the language gets no new
form.

```text
$ streamlog query family.kl1 'ancestor(ann, Y)'
Y = bob
Y = cid
Y = dot
$ streamlog query family.kl1 'listkit::split(X, Y, [1, 2])'
X = nil, Y = cons(1,cons(2,nil))
X = cons(1,nil), Y = cons(2,nil)
X = cons(1,cons(2,nil)), Y = nil
$ streamlog query family.kl1 'ancestor(cid, _)'
no
```

**What a query is.** A query is a condition, as after `once`: atoms (calls of predicates,
tables and built-ins, comparisons and equations) separated by `,` in the KL1-flavoured
syntax and by `.` in the formal one, in the syntax of the program's root file, with operator
and list notation. A full stop may end it in the KL1-flavoured syntax; in the formal one
nothing does. It has no binder, negated call or aggregate. Its variables are
found as those of a clause head are: in the KL1-flavoured syntax every capitalised
identifier, in the formal syntax every identifier that names nothing declared; each `_` is a
variable of its own that no answer shows. Their types are inferred as those of implicit
variables are (*Implicit variables*); where nothing fixes a type, write the variable with
an ascription, `(X : list(int))`.

The query becomes a pure clause of a generated predicate whose parameters are its variables,
all of mode `−`, and the initial process asks it in place of the program's own:

```text
pred query : −τ₁ × … × −τₙ
query(x₁, …, xₙ) :- <the query> . 0
P₀ = (∃x₁:τ₁) … (∃xₙ:τₙ) once query(x₁, …, xₙ) . 0
```

So a query is checked like any clause: it is well-typed, its instances are determined, and
it is well-moded, which here means that every answer gives each variable a ground value. A
query that leaves a variable unbound, or passes one where a predicate wants an input, is
refused with the message of the checker. The predicate is called `query`, or `query_1`, … if
the program declares that name; a query without variables gets a parameter that no answer
shows. A predicate of a library module that the program does not include is refused with
the include line that would bring it in. Messages about the query stand under the file name
`<query>`.

**Answers.** Each answer is a line, `X = cons(1,nil), Y = nil`: the values of the variables in
the order in which they first occur, in their written form (§1.2; *Values*), as a run writes them on a
channel (since 0.4.18; lists stood in list notation before). A query without variables answers `yes`. When there is no answer at all, `no`.
The answers come from the pure engine of the parallel runtime, one at a time as they are
found, in the order of the reference traversal (§3.4, Lemma 6) and as often as the
traversal yields them; the tests hold the engine to the reference machine on this. A search
without end gives its answers as it finds them and goes on.

| Option | Meaning |
| --- | --- |
| `--answers <n>` | stop after `n` answers |
| `--max-steps <n>` | stop with status 5 when the search has taken `n` steps of the engine without finding the next answer, or in all; a step is a call of a predicate, or the return to an alternative left behind (since `1.0.0-beta.6`; each equation was one before, so a search gets further with the same number) |

Status: 0 if there was an answer, 1 if there was none, 5 at the step limit, 65 if the
program or the query is refused, 66 if the file cannot be read.

**At the prompt.** Without a query, `streamlog query <file>` reads queries from standard
input, one per line, after the prompt `?- ` (shown when the input is a terminal). After an
answer it waits for a line: `;` asks for the next answer, and any other line stops the
query with `yes`. When the search has no alternative left, the answer is the last and
`yes` follows at once; when `;` finds no further answer, `no`. The program file is read
again for every query, so it may be edited between them. A refused query prints its
messages and the prompt goes on. The status is 0 at the end of the input.

```text
?- ancestor(ann, Y).
Y = bob ;
Y = cid
yes
?- listkit::append([1], [2], X).
X = cons(1,cons(2,nil))
yes
?- ancestor(cid, X).
no
```

## Explanations

`streamlog explain <file> <query>` shows why each answer of a query holds, as one
derivation in `ext(p)` (§3.6): the clause instance that derives the atom, the atoms it
rests on, each derived in turn, down to the rows of tables.

```text
$ streamlog explain reach.sl 'path(a, d)'
path(a, d)            clause 2 of path, reach.sl:6
├─ edge(a, b)         table edge, reach.sl:3
└─ path(b, d)         clause 2 of path, reach.sl:6
   ├─ edge(b, c)      table edge, data/edges.tsv:2
   └─ path(c, d)      clause 1 of path, reach.sl:5
      └─ edge(c, d)   table edge, data/edges.tsv:3
```

**The query** is written as for `streamlog query` (*Queries*): a condition of atoms, with
variables. Its atoms must be of GPU-eligible predicates and tests, whose meaning is
`ext(p)`; any other query is refused with the reason, status 64 (top-down predicates are
explored with `streamlog ref explore` and the workspace server's stepping instead). Each
answer is explained in the canonical order `≺` of its values, under a line with the values
(`Y = c`), separated by a blank line, and shows every value in its written form (§1.2; *Values*; since
0.4.23 the empty list too, as `nil`); `--answers <n>` explains the first `n`. A query
without an answer prints `no`, status 1, and says why on standard error, in one line: an
atom of the query that matches no row (`streamlog: edge(d, d) matches no row of edge`),
or else that each atom matches rows on its own, with how many, and no values satisfy them
all together, or that a test of the query fails for every row.

**Which derivation.** An atom may have many derivations; the one shown is the same on
every run and every device. Its stage is the least `k` with the atom in `T_p^k(∅)`, so the
derivation is a shortest one; of the clauses that derive it at that stage, the first in
textual order; and of that clause's instances whose premises all have a smaller stage, the
one whose premises are least in `≺`, compared in the order of the body. An atom whose
derivation was shown above is shown again with `(as above)` and without its premises.

**The places.** A clause is named as the checker names it, `clause 2 of path`, with its
file and line. A row of a table is located where it is written: in the declaration, or in
the file it is read from (*Tables read from files*), at its line there. A test of a
built-in is marked `built-in`. Files are named as the command was given them, so a
relative root gives relative names.

**Negated calls and aggregates** (specification v0.12, since 0.2.27). A negated call is a
leaf: `¬dst(a)`, marked `no row of dst`. An aggregate shows its value and, below it, the
rows its tuples come from, each derived in turn:

```text
$ streamlog explain graph.sl 'fan(a, n)'
n = 3
fan(a, 3)                      clause 1 of fan, graph.sl:14
├─ src(a)                      clause 1 of src, graph.sl:8
│  └─ edge(a, b)               table edge, graph.sl:3
└─ count{y | path(a, y)} = 3   aggregate over 3 rows of path
   ├─ path(a, b)               clause 1 of path, graph.sl:5
   │  └─ edge(a, b)            table edge, graph.sl:3
   ├─ path(a, c)               clause 1 of path, graph.sl:5
   │  └─ edge(a, c)            table edge, graph.sl:3
   └─ path(a, d)               clause 2 of path, graph.sl:6
      ├─ edge(a, c)            table edge, graph.sl:3
      └─ path(c, d)            clause 1 of path, graph.sl:5
         └─ edge(c, d)         table edge, graph.sl:3
```

Such a program is evaluated by components (§3.6), each after those it reads, and the
stages of a component are counted on from where those of the components before it ended:
a negated call and an aggregate read components that are complete and of lower stages, and
"least stage" means least in this count.

**Relation arguments** (since 1.0.0-beta.2). A predicate with relation positions (§3.6) is asked about
with the sets written in the query. The derivation shows each atom with its sets, as the relation
instance (§3.6) that it is, and an element read from one as a `built-in`:

```text
$ streamlog explain agent.kl1 'refusal({pair("alice", "ops")}, "alice", "db", R)'
R = "a frozen system depends on it"
refusal({pair("alice","ops")}, "alice", "db", "a frozen system depends on it")  clause 3 of refusal, agent.kl1:67
├─ person("alice")                                             table person, agent.kl1:42
├─ affected("db", "billing")                                   clause 1 of affected, agent.kl1:54
│  └─ depends("billing", "db")                                 table depends, agent.kl1:37
└─ frozen("billing")                                           table frozen, agent.kl1:38
$ streamlog explain agent.kl1 'owner({pair("alice", "ops")}, "alice", S)' --answers 1
S = "billing"
owner({pair("alice","ops")}, "alice", "billing")        clause 1 of owner, agent.kl1:59
├─ owns("billing", "ops")                               table owns, agent.kl1:36
└─ member(pair("alice","ops"), {pair("alice","ops")})   built-in
```

The set stands in the call itself: a variable that an equation binds to a set is refused, and so is
`member` of a set in the query, which needs no derivation.

**JSON.** `--json` prints one line per answer, `{"answer": {"Y": "c"}, "derivation":
[node, …]}`, each node `{"atom": "path(a, c)", "by": "clause 2 of path", "at":
"reach.sl:6", "premises": [node, …]}`, with `"as_above": true` for a repeated atom; values
are written as in the text.

The derivations are computed on the CPU by the reference machine's iteration of `T_p` (by
components for v0.12), which keeps the stage of each atom; for a large table that takes as
long as the iteration.

## Plans

`streamlog plan <file> <query> [--device <name>]` shows how the bulk engine evaluates
`ext(p)` for a query of GPU-eligible predicates, and what it did, on a device (default
`cores`, as a run computes `ext(p)` at load):

```text
$ streamlog plan reach.sl 'path(a, Y)'
component 1 of 2, recursive: path
  clause 1 of path, reach.sl:5: path(x1, x2) :- edge(x1, x2) (round 1 only: it reads no predicate of its component)
    1. edge(x1, x2)  scan; a table
  clause 2 of path, reach.sl:6: path(x1, x3) :- edge(x1, x2), path(x2, x3)
    1. edge(x1, x2)  scan; a table
    2. path(x2, x3)  join on x2; of this component: from round 2, the rows the last round added
  round 1: path +4 (4); 4 inferences; 62 µs
  round 2: path +2 (6); 4 inferences; 25 µs
  round 3: path +1 (7); 1 inference; 5 µs
  round 4: path +0 (7); 0 inferences; 2 µs
component 2 of 2: the query (query)
  the query: query(x1) :- path(a, x1)
    1. path(a, x1)  scan; select column 1 = a; complete, from an earlier component
  round 1: query +3 (3); 3 inferences; 4 µs
  round 2: query +0 (3); 0 inferences; 0 µs
cores: 2 components, 6 rounds, 10 rows derived, 12 inferences, 98 µs
```

A recursive component that takes the **dense plan** (since 0.3.25, A8) says so under its
first line: `dense, n = 4096: after round 3, each round is a product of bit
matrices of 4096 constants (`product` on metal)`, naming the device of the products: the
component's own, and on `xpu` those of its devices that computed some of them, such as
`cores, metal` (`ane` among them, where Core ML's plan puts products of that size on the Neural
Engine). It says `computed on the host, from the bits of its first matrix` if no product had
enough bits for a device. It is a component of one binary predicate whose recursive
clauses are `p(x, z) :- p(x, y), e(y, z)`, the mirror `p(x, z) :- e(x, y), p(y, z)`, or
`p(x, z) :- p(x, y), p(y, z)`, or, since `1.0.0-beta.4`, `p(x, z) :- e(x, u), p(u, v), f(v, z)`, as for the
same generation; with 64 to 65,536 constants. Since then too an atom beside `p` may be one like
`road(y, open, w, z)`, with constants, with columns that nothing else reads and in any order, and with tests on
its own variables, and a clause may ask that the two ends differ (`x ≠ z`); any other test that compares variables of
two atoms keeps the joins. It begins with joins and goes over
between two rounds, as soon as the next joins would go through about as many rows as such a matrix has
elements; so the closure of a graph with few arcs goes over once many pairs are derived (until
`1.0.0-beta.2`: after the first round or never, with 256 to 16,384 constants, and only if one pair
in 32 was there at the start). Its rows, its rounds and its inferences are those
of the joins; only how a round is computed differs.

A recursive component whose recursive clauses all pass the same argument on, as the first of these forms does with
`x` and its mirror with `z`, is evaluated for one value of this argument after the other (since `1.0.0-beta.5`) if it has more
constants than the dense plan takes, or if a sample of its values says that it will hold few of all pairs. It says so under its first line: `for each value: after the first round, …`.
Rows, rounds and inferences are those of the joins here too. A value goes through all rounds before the next one
begins, so the rounds have no time of their own: that of the second is the time of all rounds after the first.

A component of one or several predicates with two arguments whose recursive clauses are chains goes on **row by row** when its joins take too long for the new rows that they find, or when a round is too large for them (since `1.0.0-beta.17`), with 64 constants or more, often after the second round. In a
chain the atoms lead from the first argument of the head to the second, each to the next by one variable: `alias(x, w) :- points(y, x), same(y, z), points(z, w)`. They may be read in either direction, atoms
of other components may be as for the dense plan, and the clause may ask that the two ends differ. The component says `row by row: …` under its first line. Rows,
rounds and inferences are those of the joins, and each round has its time. If it is one predicate that the dense plan takes, it goes over to that as soon as a round is large enough.

Any other recursion over predicates with one to four arguments is evaluated **by indices** under the same condition (since `1.0.0-beta.18`), with 64 constants or more, unless a recursive clause of it has an aggregate or computes a value. The
component says `by indices: …`. The clauses are still shown in the order in which they are written; the indices choose their own. Rows, rounds and inferences are those of the joins.
Clauses without recursion are evaluated by indices too (since `1.0.0-beta.19`), if the joins would have more than a million pairs and eight for each row that they read, and a sample derives each row four times or more; or if there is no memory for the joins.

**What it shows.** The derived predicates the query reaches, by the strongly connected
components of their dependency graph, in the order they were evaluated; a component is
recursive if a rule of it reads a predicate of it. Each rule is written as the engine sees
it: after its equations are solved, so equal variables are one, numbered `x1`, `x2`, …, and
a constant stands where a variable was equated to it. Its atoms are evaluated in the order
they are written, there being no optimizer: the first is scanned, each later one joined to
the rows so far on the variables they share (a product if they share none); constants and
repeated variables select rows; a test is applied as soon as its variables are bound; a
negated call (v0.12, since 0.2.28) is an anti-join, `¬path(a, x1)  anti-join on x1: keeps
the rows that match no row; complete, from an earlier component`, and a negated test is
shown as the inverse test (`¬(b < x)` as `ord::le(x1, b)`); an aggregate (since 0.2.36)
is a reduction, `x3 = count{x2 | edge(x1, x2)}  reduce per x1 over distinct tuples, 0
where no row matches, then join; a table`; an integer built-in is a computation per row,
`int::add(x2, 10, x3)  x3 computed per row (arith; a row that divides by zero goes)`; and a
predicate that makes values the devices do not compute (rationals, strings, sets) is read
as `a table computed at load on the CPU (values the device does not compute)`. In a
recursive component a rule is evaluated in the first round as written, and from the second
round once for each of its atoms on a predicate of the component, that atom reading only
the rows the last round added (semi-naive evaluation), so a rule that reads no predicate
of its component runs in the first round only. Each round lists the rows every predicate of
the component gained, with its total, the inferences (the head rows the rules derived, new
or not) and the time; the last round of a component adds nothing.

Everything but the times is the same on every device (on `xpu` the components may run on
different members). The device `rows` evaluates by the definition and counts no rounds.
A query over other predicates is refused with the reason, status 64.

**`run --bulk-report`** writes the same report of the evaluation of `ext(p)` at load, for
all GPU-eligible predicates of the program, to standard error before the run starts, on
the device of `--device` or else on `cores`; standard output is the run's as always. What
queries ask of sets that tasks hold (relation parameters) is computed when they ask, not at
load: `run --counters` counts it, with the device, and the report says so if there is nothing
else.

## The workspace server

`streamlog mcp` serves StreamLog to an assistant over the Model Context Protocol, on
standard input and output, after Smalltalk's Workspace and Transcript (ROADMAP,
*Decided*, item 32). It works on the files of one directory, which stay the source: every
call reads them afresh, and nothing is kept in an image.

```text
streamlog mcp [--root <dir>] [--transcript <file> | --transcript none]
```

`--root` is the directory (default: the current one); the plugin `streamlog` starts the
server with `--root ${CLAUDE_PROJECT_DIR}`. The memory limit is 2 GiB, or four fifths of what the machine
has if that is less, unless `--max-memory` says otherwise, since an assistant starts the server without being asked.

### Tools

A program is named by its **root file**, the one with `main`, relative to the directory.

| Tool | What it does | Changes |
| --- | --- | --- |
| `check` | parses, checks and elaborates the program; `ok` and the warnings, or the messages with file, line, column and the source line | nothing |
| `definitions` | without `name`, every name the program declares, with its kind, signature, file and line; with `name`, its declaration and clauses as written, and with `expand` what they expand to | nothing |
| `define` | adds or replaces definitions in a file of the program (below) | the file |
| `remove` | removes the declarations and clauses of names from a file, under the same rule | the file |
| `query` | asks a query as `streamlog query` does (*Queries*); the first answers (10 by default, at most 50 a call), and a handle while the search has alternatives left | nothing |
| `explain` | explains the answers of a query over GPU-eligible predicates as `streamlog explain` does (*Explanations*): the first answers (10 by default, at most 50 a call) with their trees as text and as data, and the number of answers in all; with no answer, `no` and the reason. Bounded by `budget`, the atoms the iteration of `T_p` derives over all its iterations (default 10,000,000), so its result is reproducible | nothing |
| `run` | runs the program on the parallel runtime (`machine: "pim"`, one worker by default) or on the reference machine (`"psi"`), with input lines given up front; the events as `--trace` prints them, and the state of the run (below) | nothing |
| `explore` | every interleaving, as `ref explore` (*Every interleaving*): the traces, the deadlocks with their schedules, a fair run that never ends; `complete` is false when a bound cut it off | nothing |
| `test` | `streamlog test` on files or directories, with its exploration and the host that the lines of a file describe; a file whose runs spent their budget is *not concluded* rather than failed | nothing |
| `next` | goes on with an open query (more answers) or a paused run (a new budget), or ends it with `close: true` | nothing |
| `start` | starts a **live run**: as `run`, but when it is quiescent with no input left it stays open, *waiting*, with the channels it receives on | nothing |
| `offer` | gives a live run an input (`c?v` or `c v`, R-IN) and lets it go on until it halts, waits again or spends its budget; an input for a channel that no task of the waiting run receives on is refused | nothing |
| `events` | the events a run has kept, and for a paused run more of them, with a new budget; a waiting run stays waiting | nothing |
| `inspect` | lists every task of a run paused between calls (since 0.3.20): its status, where it stands, the mailbox it waits on and how full it is, and the owner of the future it waits for, named as the reports name tasks; the run goes on with the next call | nothing |
| `stop` | ends a run from outside (status 4), with the events it kept, what the machine says of the state it ended in, and on the parallel runtime the run's counters, as `run --counters` reports them (since 0.3.20) | nothing |
| `ref_start` | starts the reference machine on a program, to be stepped; gives its state (below) | nothing |
| `ref_step` | takes transitions of the reference machine: of the task named (`0.L`, `0.s1`), of the rule named (`R-SEND`, or `send`), or with neither the next ready task in turn, `count` of them (default 1, at most 10,000); `input` takes R-IN with that value on a task receiving on its channel. Each transition is given as its task, its rule and its label; a series ends early at R-HALT, when only inputs are enabled, or when the task or rule named has nothing enabled | nothing |
| `ref_state` | the state of a stepped reference machine | nothing |

The state of the reference machine lists every task with its status (`run`, `srch`,
`waitf(φ)`, `waitc(c)`, `blk(c)`), its process and the transition it has enabled, named by
its rule (`R-RECV`; `R-IN on inp: needs an input`; `none (suspended)`), then the mailboxes
with their messages and capacity, the futures, and whether the state is well-typed: the
validator of §4.1 runs after every transition and on every state shown, and checks the
search invariant of a searching task against the traversal witness it carries, never by
searching for a prefix, which can hang (R19).

The tools that change nothing carry the annotation `readOnlyHint`; `define` and `remove`
carry `destructiveHint`. Every result is given as text, much as the command line would
print it, and as structured data. A value has its written form (§1.2; *Values*) in answers
(`X = cons(1,cons(2,nil))`, in the data `{"X": {"value": "cons(1,cons(2,nil))"}}`) as in events
(`out!cons(1,cons(2,nil))`), which so compare with `% events:` lines. Before 0.4.23 answers had lists in
list notation, with the written form beside it in the data as `canonical`.

### Writing definitions

`define` takes `program`, `text` (items in the syntax of the file) and `file` (the file to
change, the root by default; one of the program's own files):

- A name the file declares has its declaration and all its clauses replaced by those in the
  text, where they stood. Clauses without a declaration replace the clauses and keep the
  declaration. `main` replaces the initial process. A new name goes before the initial
  process, or at the end of a file without one.
- A name declared in another file, or whose items are interleaved with those of another
  name, is refused.
- The change is made on a copy of the text; the whole program is loaded from its root with
  the copy, checked and elaborated, and only then is the file written, to a temporary file
  renamed over it. Before the rename every file the check read is compared with what it
  read; if one changed meanwhile, nothing is written. A file that starts with a byte order
  mark is written back in its encoding, with the mark; one without stays UTF-8. A message
  about the new text names `<text>` and its line there.
- The result says, for each name, whether its declaration was replaced, added or kept, how
  many clauses were removed and added, and the lines where it now stands, with the
  program's warnings.

"The whole program" is the program read from the root given: another program that includes
the same file is not checked. These writes bypass the client's own permissions for editing
files and its change tracking (Claude Code shows no diff of them, and its rewind does not
undo them); each is in the transcript, and the project belongs under version control.

### Budgets and the states of a run

Every evaluation is bounded by a **budget of steps** (`budget`), so that what it returns is
reproducible: steps of the pure engine for `query` (10,000,000 by default), transitions for
`run` and `next` (1,000,000) and `explore`, and for `test` the transitions of each run. A
**backstop of time** (`seconds`, 60 by default) ends a call the steps have not ended, since
a single step can be long; a call it ends is marked `reproducible: false`, and so is every
later pause of that run. On the parallel runtime the budget is granted in slices of 4,096
transitions; with one worker the point at which a run pauses is the same every time.

A call leaves a run in one of these states:

| State | Meaning | `status` |
| --- | --- | --- |
| `halted` | R-HALT, `✓` or `δ`, with the deadlock report for `δ` | 0 to 3, as `streamlog run` |
| `stopped from outside` | the inputs given were used up while the run waited, as at the end of standard input; also a run closed by `close` or to make room | 4 |
| `resource stop` | the limit on tasks or memory | 5 |
| `paused` | the budget is spent, the backstop took, or 10,000 events wait to be taken: `next` or `events` goes on | none: a paused run has no outcome |
| `waiting` | a live run (`start`) is quiescent and has no input left: tasks receive on the channels named, and `offer` gives one an input | none: the run has not ended |

A run that waits for the environment with inputs still to give takes the next one, as
`streamlog run` reads standard input. A call returns at most 200 events and says how many
more are kept.

**Handles.** At most 16 queries and runs are open; opening another closes the oldest, and
the result and the transcript say which and what became of it (a run is stopped from
outside). **Cancellation**: a call the client cancels (`notifications/cancelled`) stops at
its next slice and gets no response; the answers or events it found stay with its handle
and come with the next `next`, and a first `query`, `run` or `start` that is cancelled is
dropped. A cancelled `explore` stops within 256 states, a cancelled `test` after the file
it is testing; neither keeps anything to go on from.

### Files and the transcript

The directory and every path are resolved, symbolic links included, before the server
reads or writes: a file outside the directory is refused, and so is an include line or a table (`from "…"`) that
leads outside it, whichever tool loads the program. The server runs no shell and opens no network connection.
(Until `1.0.0-beta.11` tables were not held to this, nor what the programs of the tool `test` include.)

Every call appends one entry to `.streamlog/transcript.log` (the time in UTC, the tool, the
program, a summary, and the first lines of answers, events or messages), in one write, to the
file opened by its path for that entry, so that two servers in one directory never mix their
lines. At 10 MiB it is renamed to `transcript.log.1`, under a lock file that names its owner
and is taken over after ten seconds if a server died holding it. The directory gets a
`.gitignore` of `*`. Watch it with `tail -f .streamlog/transcript.log`.

### The protocol

One JSON-RPC message per line. The server serves both eras of MCP on one process: the
stateless revision 2026-07-28 (`server/discover`; the protocol version and client
capabilities in the `_meta` of every request, checked on each, `-32022` for a version it
does not serve; `resultType` and `serverInfo` in `_meta` on every result; `ttlMs` and
`cacheScope` on `server/discover` and `tools/list`), and the `initialize` handshake of
2025-11-25 and 2025-06-18 with `ping`. Tools are its only capability. It ends when standard
input ends.

## Values

Values appear in the output of a run, in inputs, and in test scripts. A value is an integer,
a rational, a string, a constant, a constructor applied to values, or a set `{v₁, …, vₙ}`.
Output is canonical: no spaces, set elements in the canonical order `≺` without duplicates
(§1.2), for example `pair(42,done)` and `{b,c,d}`. A rational is written in lowest terms
with the sign in front, `-1/2`, and an integer value is written as an integer on a channel of
either type, `2` and not `2/1` or `4/2`. On input, a set may be written in any order and
with duplicates, and a value is read at the payload type of its channel: at `rat` an
integer or rational literal (`4/2` is `2`), at `int` an integer literal only, so `4/2` is not
an input for an `int` channel. A list may be written in list notation, `[1,2,3]`; output
writes it with its constructors, `cons(1,cons(2,cons(3,nil)))`. Values that cross the
environment boundary contain no channels or futures (§3.2).

This *written form* is the only one (§1.2, specification v0.13.12): traces, reports, the answers of
`query` and `explain`, the plans of `plan` and the workspace server show a value in it (the account of a
deadlock may cut a long one short). List notation is
notation of programs, so `streamlog fmt` prints it, and so does a message that quotes a condition of the
program. JSON and tab-separated files are encodings of values with rules of their own (*JSON at the
boundary*, *Sets written to files*).

```
value ::= integer | rational | string
        | name [ '(' value (',' value)* ')' ]                  a constant, or a constructor
        | '{' [ value (',' value)* ] '}'                       a set
        | '[' [ value (',' value)* [ '|' value ] ] ']'         a list
        | '(' value ')'
```

The tokens are those of a program (*Lexical rules*), with white space between them and a
comment after them as there. A value has no operators, no ascription and no variables: `1 + 1`,
`(1 : int)` and `x` are refused, and `x` is a constant only if the program declares it. A string
is written on output as a literal that denotes it.

## Host interface of `streamlog run` and `streamlog ref run`

`streamlog run` executes a program on PIM, the parallel runtime; `streamlog ref run`
executes it on PSI, the reference machine. Both connect the environment channels of the
program (`Ext`) to the standard streams by the same line protocol.

- **Output.** Each output event `c!v` is written to standard output as one line, `c!v`.
- **Input.** Each line of standard input is one input event, written `c?v` or `c v`, in UTF-8.
  The name ends at the first `?` or white space; a `?` after it belongs to the value. White space
  around `c` and `v` has no meaning, and a line may end in CR LF. Blank
  lines and lines starting with `%` are skipped, and a byte order mark (UTF-8) at the start of the
  input is no part of its first line. A line that is not UTF-8 is reported and skipped. A line is read only when the run is
  waiting, that is, when the state is quiescent (§4.4): some task is receiving on an
  environment channel and nothing else can move. A line that is malformed, names a channel
  on which no task is receiving, or carries a value that is not of the channel's payload
  type is reported on standard error and skipped; it is never delivered. While the host has
  something to deliver to the waiting run (a timer of the module `host` is pending), a line for
  a channel on which no task receives yet is not skipped but waits, and the lines after it
  wait behind it: the timer may bring the program to its receive (since 0.3.41; before, such a
  line was lost). A line for a channel on which no task of the program ever receives, because
  the program only sends on it, is reported at once.
- **Diagnostics.** `err(e)` and `caught(e)` events, the deadlock report and all other
  messages go to standard error. `caught(e)` (v0.13) reports a failure of a member of a
  group, which the group caught: it is not an error of the run.
- **`--trace`** writes the complete visible trace to standard output instead, one event per
  line and in order: `c!v`, `c?v`, `err(e)`, `caught(e)`, and the outcome `✓` or `δ`.
- **`--io json`** (0.3.13) puts JSON on both sides instead, one value per line (*JSON at
  the boundary*, below).
- **`--inputs eager`** (0.3.13): an input line is offered as soon as a task receives on its
  channel, while the program can still move, and not only when it waits. Lines keep their
  order: one for a channel on which no task receives yet waits, and the lines after it
  wait behind it; when the run is quiescent and no timer of the host is pending, such a line
  is reported and skipped, as without the option. §3.2 allows both ways (item 2); the default, `--inputs quiescent`,
  keeps a run reproducible from its inputs, and an eager run is not.
- **Errors** are `fail`, `poisoned(e)`, and since v0.13 `closed` (a receive at the end of a
  stream, or a send to a channel no one can receive from), `dropped` (a promise carried by
  a message that no one can receive any more) and `aborted` (a member removed after its
  group failed). `err(e)` and `caught(e)` name them without the namespace `std::` of their
  constructors: `err(poisoned(closed))`.

### Services of the host

A program that includes the module `host` (*The standard library*) asks the host for the
time, timers, random numbers, its arguments, environment variables, files and TCP connections
(*TCP*, below). The module sends each request on its environment channel `host_out` as `host::req(n, r)`, numbered by its
server, and `run` and `ref run` answer it, instead of printing the line, with
`host::rep(n, y)` on `host_in`. Replies are inputs of the run (§3.2): they are delivered
when the run waits, as every input is, or as soon as they exist with `--inputs eager`. A
timer's reply exists from its time on; a run that waits only for timers sleeps until the
first is due, and a run that waits for nothing else ends with its last timer. With
`--trace`, requests and replies appear in the trace as the lines `host_out!…` and
`host_in?…`. The replies are the values of `host::reply` in the table of *The standard library*, with
`host::time(t)` for `now`, `host::fired(t)` for a timer, `host::number(x)` for `random`, `host::strings(l)`
for `args`, and `host::opened(address)` for a link. The requests:

| Procedure | Request in the trace |
| --- | --- |
| `now` | `host::time_now` |
| `after(K, ms, F!)`, `alarm(K, ms, name, F!)`, `cancel(K, name)` | `host::timer(ms)`, `host::named_timer(ms, name)`, `host::stop_timer(name)` |
| `random(K, n, X)`, `args`, `env(K, name, Y)` | `host::draw(n)`, `host::arguments`, `host::variable(name)` |
| `read_file(K, path, Y)`, `list_dir(K, path, Y)` | `host::read(path)`, `host::list(path)` |
| `write_file(K, path, text, Y)`, `append_file` | `host::write(path, text)`, `host::append(path, text)` |
| `listen(K, address, X)`, `connect(K, address, ms, X)` | `host::open_listener(address)`, `host::open_connection(address, ms)` |
| `accept(L, ms, X)` | `host::of_link(l, host::next_peer, ms)`, `l` the number of the request that opened the link |
| `receive(C, ms, Y)`, `receive_line` | `host::of_link(c, host::some_text, ms)`, `host::of_link(c, host::one_line, ms)` |
| `send(C, text, ms, Y)`, `send_line` | `host::of_link(c, host::put_text(text), ms)`, for `send_line` with `\n` at the end of the text |
| `finish(C, Y)` | `host::of_link(c, host::end_output, 0)` |

```kl1
:- include(host).
:- ext out : ch(int).

main :- host::start(K), host::random(K, 6, X), out ! X.
```

- **`--seed n`**: the seed of the random numbers. Without it the seed comes from the
  clock, and the run says on standard error which seed it used, so that a run can be
  repeated: `streamlog: random numbers from the seed 7 (--seed 7 repeats them)`. The
  numbers are a fixed function of the seed (xorshift), the same on every system.
- **`-- args…`**: the arguments for the program, after every option of `streamlog`.
- **`--allow-env`**: environment variables may be read. Without it the reply is
  `host::failed("not allowed")`, which is data and no error: environment variables often
  hold secrets.
- **`--allow-read <path>`, `--allow-write <path>`** (0.3.15, each repeatable): files may be
  read (and directories listed), written and appended to inside the directory `<path>` and below
  it. If `<path>` is a file, that file alone is granted (since 1.0.0-beta.2); one to write need not exist
  yet, but its directory must. Nothing is granted without them, and writing does not grant reading. A path is
  relative to the run's working directory. It is allowed if it lies inside a granted
  directory both as written, with `.` and `..` taken out, and with symbolic links
  followed, so neither `..` nor a link leads out. A write through a link that leads
  nowhere is refused too, since it would create the file wherever the link points. A path
  outside is refused before it is looked up, so the reply does not tell whether it
  exists. The grant of a path that does not exist, but for a new file to write, is a usage error
  (status 64).
- **Files are text in UTF-8, whole.** A failure is `host::failed(why)`, data again:
  `"not allowed"`, `"not found"`, `"not UTF-8"`, `"a directory"`, `"not a directory"` (`list_dir` of a
  file), `"permission denied"`, or the system's message. The words in quotation marks are the same on every system.
- **A deadline races the work it bounds** (`examples/workflow.kl1`): the work and an
  alarm send on one channel, and whoever receives takes every message that will come; on
  success it cancels the alarm, so the deadline's message comes at once and nobody waits
  for it. A send to a channel nobody can receive from any more fails (R-SEND-GONE), so
  the alarm's message must be received, not left behind.
- **The server runs in a group of its own.** A client that a group of the program
  removes (R-KILL) leaves the server's stream marked `aborted`, and the server, reading
  to its end, fails (R-ON-ERR); in its own group that is caught, shows as
  `caught(poisoned(aborted))`, and is no error of the run.
- **A client removed while it waits for a reply** harms no other (0.4.3): its reply comes
  all the same, finds nobody, and shows as `caught(closed)`. Until then the server failed
  with it, and the rest of the program lost the host. A timer (`after`, `alarm`) that the
  removed client waited for is cancelled, so the run does not wait for it: the server sends
  `host::hang_up(n)` on `host_out`, `n` the number of the request.
- A program without the module `host` is not affected: `host_out` and `host_in` are then
  ordinary channels of the line protocol.
- **In a test** the lines `% host-…:` of the file say what the clock, the files and the network
  are (*The host of a test*, below). Without them `streamlog test` answers nothing, and neither
  does the tool `run` of the workspace server `streamlog mcp`: the replies are then given as input
  lines (`lib/tests/host.kl1`).

### TCP

Since `0.4.4` the module `host` opens TCP listeners and connections for `run` and `ref run`.
An echo server:

```kl1
:- include(host).
:- ext log : ch(string).

main :- host::start(K), host::listen(K, "127.0.0.1:7000", X), begin(X).

:- proc begin(+host::link).
begin(host::link(L, Address)) :- log ! Address, serve(L).
begin(host::no_link(_)) :- log ! "cannot listen".

:- proc serve(+snd(host::order)).
serve(L) :- host::accept(L, 0, X), take(X, L).

% A worker for each connection, in a group of its own.
:- proc take(+host::link, +snd(host::order)).
take(host::link(C, _), L) :- new W : fut(std::outcome), group W! worker(C), serve(L).
take(host::no_link(_), L) :- serve(L).

:- proc worker(+snd(host::order)).
worker(C) :- host::receive_line(C, 60000, Y), answer(Y, C).

:- proc answer(+host::reply, +snd(host::order)).
answer(Y, C) :-
    if host::text(T) = Y then host::send_line(C, T, 60000, _), worker(C) else true.
```

```text
$ streamlog run echo.kl1 --allow-listen 127.0.0.1:7000 --inputs eager
log!"127.0.0.1:7000"
```

- **Links.** `listen`, `connect` and `accept` give `host::link(E, address)` or
  `host::no_link(why)`. `E` is an end of type `snd(host::order)`, on which the other
  procedures ask; the address is the one listened on, with the port that the system chose if
  port 0 was asked for, or that of the other side. `why` is a reply: `host::failed(…)`,
  `host::late`, or `host::ended`.
- **A link lives as long as some task holds its end.** There is nothing to close: when no
  task holds the end any more, because the last one has let go of it, has ended, failed or
  been removed with its group, the host closes the socket. It does so soon and beside the
  program: a `connect` to the address of a listener that was let go of a moment ago may still
  give a link, on which nothing comes. What was sent before still arrives, however long the other side
  takes over it, also after the end of the program, which waits for that; it is given up when the other
  side takes nothing for five seconds, or when the run is told to end (SIGTERM, Ctrl-C). A task that waits for a reply holds the link until it has it.
- **Time limits.** The number in every request that can wait is a limit in milliseconds; 0
  means none. It counts from the request on: for `receive_line` it is the time for the whole line,
  however often a piece of it comes. After it the reply is `host::late`, and nothing is lost: a
  connection or a text that comes later is there for the next request, what has come of a line stays,
  and a text being sent goes on.
- **Text** is UTF-8. A character that comes in pieces is held back until it is whole. Lines
  end with `\n` or `\r\n`; the last one may have no end; one may have 65,536 characters.
  After `host::failed("not UTF-8")` and `host::failed("line too long")` nothing more can be
  received on that connection; sending goes on. Bytes that are not text cannot be sent or
  received.
- **Other reasons** of `host::failed` are `"not allowed"`, `"refused"`, `"connection lost"`,
  `"address in use"`, `"address not available"`, `"unreachable"`, `"no such host"`,
  `"permission denied"`, `"too many connections"` (of `connect`), an address that is none, or
  the system's message. A send can be `host::done` although the other side has just gone:
  the system took the text, and only a later request finds the connection lost.
- **`--allow-listen <address:port>`** and **`--allow-connect <host:port>`**, each repeatable,
  grant addresses; without them every request is `"not allowed"`. The port may be `*`, any
  port. An address is compared as it is written, a name without regard to case: a grant of
  `localhost:7000` does not grant `127.0.0.1:7000`. A program listens on every interface only
  with an address that says so, `0.0.0.0:7000` or `[::]:7000`.
- **`--max-connections <n>`** (256): how many connections are open at a time. Further ones
  wait in the system's queue until one is closed; `connect` fails instead. Each connection
  takes one open file, of which the system may allow a process few (`ulimit -n`), and two
  threads: this is made for hundreds of connections, not for tens of thousands.
- **A program that does not receive holds the other side back.** The host reads at most 64 KiB
  ahead of it for each connection.
- **When the run waits.** A run with a request open waits for it, also after standard input
  has ended; SIGTERM or Ctrl-C ends a server, with status 4. Replies are inputs: by default
  one is delivered when the run is quiescent, so a long computation for one connection holds up
  the others. Run a server with `--inputs eager`.
- **A recorded run** (`--record`) has what came over the network in its record, and its
  replay needs no network. A test gives the replies as `% input:` lines
  (`lib/tests/tcp.kl1`). In a trace a link has the number of the request that opened it, and
  `host_out!host::hang_up(n)` is the end of link `n`.
- **Nothing is encrypted.** The standard library has no TLS and StreamLog takes no
  dependency for it: what is sent can be read and changed on the way. Listen on the
  loopback interface, and put a proxy with TLS in front of a server that others reach.

### JSON at the boundary

With `--io json`, `run` and `ref run` write each output event as one line of JSON,
`{"channel": "c", "value": v}`, and read each input line in the same form. Values are mapped as
`--write` maps them (*Sets written to files*): an integer as a number, a rational whose decimal
ends as that number, any other rational as `{"rat": "n/d"}`, a string or a constant as a string,
a list or a set as an array (a set in the order `≺`), and a constructor with arguments as an
object with one member, `{"std::failed": ["std::fail"]}`. An input is read at its channel's
payload type, so `"a"` is a string for a `string` channel and the constant `a` for a channel of
a data type, and `0.25` and `{"rat": "1/4"}` are the same input for a `rat` channel. Numbers and
strings are read as in a JSON table file (*Formats*): `5.0` and `1e2` are integers, `2.5` is
none; a `rat` channel takes no string. A list may also be written with its constructors,
`{"cons": [1, "nil"]}`, and `null`, `true` and `false` are no values. The members may stand in
either order, each once (a line that has a member twice is skipped with a message, since 0.4.17);
members of other names are ignored, so an input line of `--trace`, with its
`"input": true`, can be given back as it is. A line that is not such an object, names no
environment channel, or carries a value of another type is reported on standard error and
skipped, as a line of text is. Blank lines and lines starting with `%` are skipped. In a string
written, `"`, `\`, the characters below U+0020, U+2028 and U+2029 are escaped, and every other
character stands for itself.

With `--trace` every event is a line of JSON, in order: outputs as above, inputs with
`"input": true`, `{"err": e}` and `{"caught": e}` with the error as a value of
`std::error` (`"std::fail"`, `{"std::poisoned": ["std::closed"]}`), and the outcome
`{"outcome": "✓"}` or `{"outcome": "δ"}`. Diagnostics stay text on standard error. With
`--write`, a written channel goes to its file as before.

```text
$ printf '{"channel": "ask", "value": {"rat": "7/3"}}\n' | streamlog run p.sl --io json
{"channel": "outr", "value": {"rat": "7/3"}}
```

### Exit statuses

The exit status of `run` and `ref run` says how the run ended (§5, X1 to X5):

| Status | Meaning |
| --- | --- |
| 0 | Successful: the run halted with `✓` and no `err`; a `caught(e)` is not an `err` |
| 1 | Completed with errors: `✓`, and some `err` was emitted |
| 2 | Deadlocked: `δ`, no `err`. The deadlock report precedes the exit |
| 3 | Deadlocked with errors |
| 4 | Terminated from outside: standard input ended while the run was waiting, or SIGTERM or Ctrl-C came (*Stopping a run*). No outcome is reported, since the run has none |
| 5 | Resource stop. `run`: the limit on live tasks was reached. `ref run`: the step limit given with `--max-steps` was reached, or the process of a task, or a goal of its search, nested more than 50,000 levels (it grows with every call that is not the last of its body). Both: the memory limit was reached (`--max-memory`). A diagnostic precedes the exit |

The other statuses belong to the tool and not to a run. They mean the same for every command:

| Status | Meaning |
| --- | --- |
| 64 | Wrong usage: an unknown command, option, device, channel, format or encoding on the command line, a missing or wrong value, a directory to grant that does not exist, or a query of a kind that `explain` or `plan` does not show |
| 65 | The program, or the query, is refused. This includes a file that it includes and a table file that cannot be read |
| 66 | A file or directory named on the command line cannot be read, or the file is not text in its encoding: the program, the record of `replay`, a path of `test` |
| 69 | This machine does not have the device |
| 70 | An internal check failed: a mistake in StreamLog. The message says where to report it |
| 73 | A file cannot be written (*Sets written to files*, `--record`) |
| 141 | The reader closed standard output early |

The commands that do not run the program for its events use these besides:

| Command | Status |
| --- | --- |
| `check`, `fmt` | 0 the program is accepted |
| `query`, `explain` | 0 there was an answer, 1 there was none; `query` 5 at the limit of `--max-steps`, and 0 at the end of a prompt |
| `plan`, `devices`, `help`, `--version` | 0 |
| `test`, `conform`, `device check` | 0 everything passed, 1 something did not |
| `ref explore` | 0, 1 or 5 (*Every interleaving*) |
| `replay` | 0 the run is an execution of the reference machine, 1 it is not, or the file is no record |

### Stopping, recording and options of a run

**Stopping a run** (0.3.40). SIGTERM and SIGINT (Ctrl-C), or Ctrl-C and Ctrl-Break in a
console of Windows, end a run of `streamlog run`, not the process: the tasks stop at their
next safe points, what the run had shown is printed to the end, and a diagnostic says what
ended the run, whether the state was quiescent, and whether an `err` had been emitted
(specification §5, X4). Then come the reports that were asked for (`--counters`,
`--record`, `--batches`), and the status is 4. If the run had halted just before, it has its
outcome and that status.

- A run that does not stop within 5 seconds, because nobody reads its output or a worker is
  inside a long evaluation, is given up: the process ends with status 4 and says that its
  last outputs, counters and record are missing.
- A second signal of the same kind ends the process at once, as if it were not handled.
- A signal that the process was started ignoring (`nohup`) stays ignored.
- The other commands do not handle signals: they end at once.

**Task names.** The deadlock report and the report of an interrupted run name each task by
the path by which it came to exist (§3.1): `0` is the initial task, R-PAR makes `0.L` and
`0.R` of it, and the k-th task that a task spawns (or makes in a new group) is its
`s<k-1>`, so `0.s0.s1` is the second task spawned by the first task the initial task
spawned. The names do not depend on the schedule, and `run` and `ref run` give the same
task the same name (since 0.3.18; `run` numbered its tasks before).

**Record and replay** (0.3.19). `streamlog run <file> --record <rec>` writes a record of the
run, and `streamlog replay <file> <rec>` runs the reference machine along it and checks
that the run of the parallel runtime is one of its executions, validating every state as
`ref run` does (`--no-validate` skips that; `--max-steps <n>`, default 10,000,000, bounds
the replay). Status 0 and a line on standard output if it is; status 1 and the first step
the reference machine cannot follow if not.

The record is text, one entry per line after the header `% streamlog record 2`: `alloc
<task> <n>`, the channels each task allocated, in order, by the runtime's numbers; `chan <n>
send|recv <task>`, the steps on each channel in their order, those of `on` included; `member
<task> <k>`, for a member of a group, how many times it bound a future, made a task or a
group, or ended (a failure in the group cuts such steps off); `event <task> <label>`, the
visible events in their order, inputs and errors included; and `status <s>`, the exit
status. (Format 1, of 0.3.19 to 0.3.41, had no `member` and left out the receives of `on`;
such a record is refused.) Tasks are named as in the reports (*Task names*). Nothing else is
needed: every other step of a task is its own and commutes with every other task's, and a
future is bound once, before anyone reads it. A task runs its allocations in program order
on both machines, so the replay pairs the runtime's numbers with the reference machine's
names.

A run that waited for input at its end (status 4) replays to the same wait. A run that was
stopped while its tasks could move, by a signal or by the limit on live tasks, has the entry
`cut` before its status (0.3.40): its record is the beginning of an execution, and the replay
follows it as far as it goes.

**Programs with v0.13's ends, capabilities in messages or groups** (since 0.3.24), and so
every program that uses the module `host` (its server runs in a group; its replies are
inputs of the record). Whether a channel is closed or abandoned depends on when tasks drop
names, which the order of the operations does not fix, so the replay searches: a step that
drops no name for good is taken at once; a step that does (a task's last use of an end, its
end, a failure, R-KILL) waits until nothing else can move, so that every decision sees the
names held as long as possible; then each such step is tried in turn, depth first, and no
state twice. So is a step that gives a group or a channel its mark: a member fails only when
the others have done what they did in the run. The summary says how many such choices it
made.
The runtime adds, for these programs, what its books saw, in the order of their lock: `drop
<task> <occ>…`, the names a task no longer holds (`12`, the send end `12+`, the receive end
`12-`); `held <task> <n>` and `gone <task> <n>`, what a send on an end read about
abandonment; `end <task> <n>`, a receive or `on` on an end that found the channel closed;
and `alloc <task> f<n>` for the futures a task allocated. The replay tries the dropping
steps in the order of the `drop` entries first; they are a hint, never a requirement.

What such a replay costs is in proportion to the length of the record, if the state of the
program does not grow. Between its steps the replay drops from the state of the reference
machine the channels and futures that nothing can reach any more, which no rule reads again;
it remembers a state it has tried by the choices that lead to it, in a few dozen bytes, and
holds only about a hundred states in full. On a shared M3 Ultra, not in a timed run, the
replay of a recorded `soak.kl1` with 99,000 entries took 21 s and 26 MiB, and that of a
service with a million entries 43 s and 110 MiB. Two things still make a replay long: a
state that is itself large, which every step copies and the validation types afresh; and a
record that no execution follows, for which the other orders of the dropping steps are tried
before it is refused, many of them where many tasks could drop names at the same time.
`--max-steps` bounds it.

```text
$ streamlog run hub.kl1 --record run.rec --workers 16
$ streamlog replay hub.kl1 run.rec
the run is an execution of the reference machine: 475 steps, outcome ✓ (22 choices of a dropping step)
```


```text
$ streamlog run sieve.kl1 --record run.rec <<< 'limit?30'
$ streamlog replay sieve.kl1 run.rec
the run is an execution of the reference machine: 1744 steps, outcome ✓
```

**Memory.** Every command takes `--max-memory <MiB>` or `--max-memory none`: the memory the process may take. Without
the option it is four fifths of the memory of the machine, or of the container if that has less (the limits of its control groups under
Linux), and never more than 2,048 MiB for `streamlog mcp`. It is a part of what there is, not of what is free at the moment, so
that a program meets the same limit on every run. (Until `1.0.0-beta.12` it was 8,192 MiB on every machine.) A run that passes seven eighths of
it stops at its next safe point, a transition of a task or a turn of a part of a search,
with status 5 and the report of an interrupted run. A single transition may allocate much
(two long strings joined, say), so if the limit itself is reached first,
the process writes `streamlog: resource stop: the memory limit of N MiB is reached` and
exits with status 5 at once, without a report. What is counted is what the system's allocator takes for each
block, and the buffers of a GPU that shares the machine's memory (`metal`, and `opencl` on a Mac with Apple silicon); both since
`1.0.0-beta.13`. The allocator also keeps memory that was given back, so the size of the process seen
by the system can be somewhat larger. The buffers of a GPU with memory of its own are not counted. A table of more than
67,108,864 rows (2²⁶) is made for a bulk query only if the limit leaves room for it, on the CPU and
on a GPU that shares the machine's memory. Otherwise the relations are computed without the device, slower
and with the same result; a run with `--device` says so. With `--max-memory none`, running out of
memory ends the process with an abort: a Rust program cannot report a failed allocation. A term that holds
the same part many times counts that part once, and whatever a run does with it (making,
sending, comparing, unifying, collecting it in a set) goes into that part once: `node(t, t)`
made two hundred times over is a value of two hundred nodes. Written out it has more leaves
than anyone can read, so printing it, or sending it on a channel of `Ext`, needs the memory of
the whole text and ends at the limit.

A run that is waiting is not ended by the machine and is never turned into `✓` or `δ` (X2). A
run that neither halts nor waits goes on (X3): `run` has no time or step limit, and `ref run`
has none without `--max-steps`. `run` writes lines that follow each other at once together; a line is
held back for a millisecond at most, and not at all once the run computes without showing
another one or waits. A reader that closes standard output early (`streamlog run p.sl
| head -1`) ends any command quietly with status 141, as a shell reports a process that a
broken pipe ended (since 0.2.30).

Options of `run`: `--workers <n>`, the greatest number of worker threads, each of them started when
there is work for it (default: the number of cores); `--quantum <n>`, the transitions a task may take before it goes to the back of those that
have used up theirs (default 256; a worker runs the newest of its tasks first, and every other one in
its turn); `--max-tasks <n>`, the limit on tasks that exist at one time
(default 1,000,000); `--bulk-report`, the report of the evaluation of `ext(p)` at load on
standard error (*Plans*).

- **`--counters`** (0.3.17): at the end of the run, also of one that a signal stops
  (*Stopping a run*), standard error tells what the run did (not when the process is ended
  at once, by SIGKILL or by an allocation that the memory limit refuses): transitions and turns, tasks that ended, how
  turns ended (waiting in a queue, parked on an environment channel, at a bulk query),
  calls and spawns per procedure, messages per channel (all channels made by one `ν` count
  together, under its name), and outputs per environment channel. Each worker counts in a
  table of its own, so counting adds no lock; without the option the run counts nothing.
  The counts of calls, spawns and messages are fixed by the program wherever its
  interleavings agree on them; transitions and turns vary with the schedule. A run with
  relation instances adds a line (0.3.37): ``streamlog: relation instances: N computed on
  the device `d` (D by the dense plan, K only for the constants asked for, L from a part of a
  recursion below), F followed from the one before, M on the CPU``.
- **`--inspect <ms>`** (0.3.22): the inspector. Every `<ms>` milliseconds, at least, the
  run is held at its workers' next safe points, standard error gets a line `streamlog:
  inspect after <t> ms: <n> task(s)` and every task that exists, with its status, where
  it stands, the mailbox it waits on and the owner of the future it waits for (as in the
  reports, *Task names*), and the run goes on. Holding the run changes no step it takes;
  it only costs the time of the pause. While every task waits for an input the run stands
  still, so its tasks are listed once per wait, after `<ms>` milliseconds of it (since 0.4.19;
  before, nothing was listed then). The workspace server's tool `inspect` gives the
  same list for a live run between calls.

```text
streamlog: inspect after 30 ms: 1 task(s)
  task 0: runnable, at a call in `count`
```

- **`--batches`** (0.3.17): at the end, a line per batch of `@gpu all` requests, in the
  order they were evaluated: its number, the device, its requests counted by the
  predicate (or relation) queried, and why it was formed: `when full` (`--batch`),
  `after the timeout` (`--flush`), or `when the workers were idle`.

```text
streamlog: 2 batch(es) of @gpu all requests
  batch 0 on cores: 2 request(s) (reach 2), flushed when full
  batch 1 on cores: 2 request(s) (reach 2), flushed when the workers were idle
```

**Bulk queries.** On `run`, the queries of `@gpu all` are collected into batches and
evaluated on a device (§5, *GPU phases*). Three options say how, and none of them can
change what a program does, because batching must not be observable:

- `--batch <n>`: a batch is flushed when it has `n` requests (default 256);
- `--flush <ms>`: or when its oldest request has waited that long (default 1), or never by
  time with `--flush none`. A batch is also flushed whenever no task can run;
- `--device <name>`: where batches are evaluated, and where `ext(p)` of the GPU-eligible
  predicates is computed when the program is loaded (default `cores`, every core of the
  processor; for batches it was `cpu`, one thread, before `1.0.0-beta.4`).
  `streamlog devices` lists the devices and says which of them the machine has. The
  devices are `cpu`, `rows`, `host`, `cores`, `metal`, `opencl`, `cuda`, `ane` and `xpu`;
  a machine with several NVIDIA GPUs has a CUDA device for each, `cuda` the first and
  `cuda:1`, `cuda:2`, … the others, listed after `cuda`. `ane` (since 0.3.26, macOS 14.4
  or later on Apple silicon) is `cores` with the products of the dense plan on the Neural
  Engine through Core ML. A device
  that the machine does not have ends the command with status 69 before the run starts. A
  device that fails later is made up for on the CPU, with a diagnostic on standard error:
  the result is the same. A program with numbers outside the 32 bits of a device's columns
  is evaluated on the CPU in the same way, without a diagnostic if no device was named.

`ref run` evaluates every query at its own transition and has no batches.

The other commands that concern devices: `streamlog device check <name>` runs the
conformance tests of [`device-abi.md`](device-abi.md) on one device (status 0 passed, 1
differs, 69 not on this machine), and with `--dense-max` also the case at the size limit
of the dense plan, 16,384 constants, a product and a closure whose results are known
(since 0.3.26; it takes long on `host`, whose kernel goes through a row for every element,
and on `ane`); after a check of `ane` or `xpu` it prints where Core ML's plan put the
products of each size it was given; `streamlog conform --device <name>` runs the cases of the
specification with the batches and `ext(p)` on that device; `streamlog bench` measures
inference rates: the pure engine with one task per worker, each of `--rounds <n>` times thirty
reversals of a list of thirty elements (default 3,000; 300 before `1.0.0-beta.7`), and the parts of its `if`
searches that idle workers took; one `all` and one `once` searched by every worker
(`--depth <n>`: a tree of `2ⁿ` leaves; the answer of `once` is at the last leaf),
integer arithmetic at four magnitudes, from a machine word to 52 words (sums of a thousand
consecutive integers, a tenth as many as rounds, once adding the numbers and once their squares),
`ext(p)` on each device (`--closures <n>`: the closures of `n` independent graphs, which
`xpu` spreads over its members; with up to 65,536 nodes they go over from joins to the dense plan,
which counts the inferences of the joins but does not make them one by one: a line under the
table says so), and batches
of bulk requests on each device, several at a time (`--batches <n>`, default 64;
`--in-flight <n>`, default 4). With `--device xpu` it first measures what rounds and batches
take on `xpu`'s members and prints it, so that the measurement is not counted in the first
timed run.
With `--dense <n,…>` (since 0.3.26) it measures only the dense plan of `ext(p)` against the
joins, for each size: the linear closure of a ring of `--parts <k>` parts (default 16, each
node with an edge to every node of the next part, a round per part) and of a random
relation of `--density <percent>` of the pairs (default 5), first by the joins on `cores`
(where they stay under the engine's limit on the rows of a table; with `--joins` on the GPUs too), then for each value of the
argument that the recursion keeps (since `1.0.0-beta.5`), then by the dense plan
on each device (`cores`, the GPUs, `ane`, or those of `--device`). Every plan must give the
same rows, rounds and inferences; it shows the time of the whole of `ext(p)` and of its
rounds alone.

Options of `ref run`: `--schedule round-robin` (the default; every execution it produces is
fair) or `--schedule random:<seed>`, `--no-validate`, which turns off the check of
configuration typing (§4.1) after every transition, and `--steps`, which writes the number of
steps the run took to standard error at its end (`streamlog: <n> steps`). That number is the
step limit the run needs: under the same schedule, `--max-steps` of that number lets it end
as it did, and one less stops it with status 5.

### Sets written to files

`run` and `ref run` take the same options to write what a program sends on a channel to a
file instead of the line `c!v`:

```text
streamlog run reach.sl --write report=reach.tsv
streamlog run reach.sl --write report=reach.json --write log=- --decimals log=2
```

- `--write <channel>=<file>`: every value sent on the environment channel goes to the file,
  and its `c!v` line is not printed; the other channels keep their lines. Each value
  replaces the file, written beside it and renamed over it, so the file holds the last
  value sent, whole. A channel on which nothing is sent leaves the file as it was.
  `--trace` still prints every event, the written ones included.
- `--write <channel>=-`: the rows go to standard output instead of the `c!v` line, each
  set as it is sent, with a blank line between two sets (read back as a table, the result
  is their union; in JSON, one value per line). Lines of other channels are printed there
  too, so `-` is meant for a program whose rows are its only output.
- `--append`: every value is added to the end of its file instead of replacing it. Not for
  JSON files, which hold one value.
- `--format <channel>=tsv|json|jsonl`: the format, where the file's extension does not
  say it (`.tsv` and `.tab`, `.json`, `.jsonl` and `.ndjson`); standard output is
  tab-separated unless this says otherwise. The names of formats and encodings are those of
  table files (*Formats*, *Encodings*).
- `--encoding <channel>=utf-8|utf-16le|utf-16be|utf-32le|utf-32be`: UTF-8, without a
  byte order mark, unless this says otherwise; UTF-16 and UTF-32 are written with their
  mark, so the file says how it is to be read.
- `--decimals <channel>=<n>`: every rational with exactly `n` places (0 to 1000), rounded
  half to even (below).
- `--crlf`: lines end in CR LF instead of LF.

**What a format holds.** A tab-separated or JSON Lines file holds a set of rows, so the channel
carries `set(τ)` where a row `τ` is `int`, `rat`, `string`, a data type of constants, or a data
type with one constructor whose arguments are such types (`pair(node, node)`, `link(a, b)`): the
cells of a row are the constructor's arguments. The rows are written in the canonical order `≺`,
each cell as a table file reads it (*Tables read from files*), so a written file reads back as
the same table. The one row that a tab-separated file cannot hold (*Formats*), the empty string as
its only cell, ends the command with status 73; write such a set as JSON Lines. A
JSON file holds a set of rows the same way, as an array of row arrays, and any other value as
follows: an integer as a number, a rational as below, a string or a constant as a string, a set
or a list as an array (a set in the order `≺`), and a constructor with arguments as an object
with one member, `{"some": [0.125]}`. The options are checked against the program before it
runs: a channel that is not an environment channel, a type the format does not hold, an unknown
format or encoding, and `--append` for a JSON file are wrong usage (status 64).

**Rationals.** Exactly, by default: a rational whose decimal expansion ends is written as
that decimal, the shortest (`25/2` is `12.5`, `-1/8` is `-0.125`, `3` is `3`); any other
as `n/d` (`1/3`), and in JSON as the object `{"rat": "1/3"}`, so that a rational and a
string never look the same (before 0.3.13, the string `"1/3"`). Both read back as the same
rational.
With `--decimals <channel>=<n>` every rational is written with exactly `n` places, a
fixed-point decimal: `25/2` is `12.50`, `3` is `3.00`, `1/3` is `0.33`. What lies beyond
the last place is lost, so this happens only when asked for. A rational exactly halfway
is rounded to the even last digit (`0.125` is `0.12`, `0.375` is `0.38`, `-0.125` is
`-0.12`), so that rounding many values does not drift in one direction. Integers of an
`int` column are written as they are.

**A file that cannot be written** (a directory that does not exist, no permission, a full
disk) ends the command at once with status 73 and a message naming the file and the
channel; what was written before stays.

**Every interleaving.** `streamlog ref explore <file>` runs a small program on the
reference machine under every schedule and reports what it found: the traces of all runs
that end, one per line as `--trace` would print them joined by spaces; for each state that
ends in `δ`, a shortest way to it (*What led to a deadlock*, below); and whether a run never ends. Inputs come from standard input, one per line as
for `run` (unless standard input is a terminal), and every run reads the next line whenever
it is waiting, so they are offered to every interleaving at the same point; a run that is
waiting when they are used up ends there, without an outcome. They are read to their end
before the first run; if that takes more than a second, a note on standard error says what the
command waits for. A program of which no task ever receives on an environment channel takes no
input, and standard input is not read (both since 0.3.41).

- **What led to a deadlock** (since 0.4.21). Of the moves of a shortest schedule, those by which
  tasks start, reach one another and end are told, one per line, with the message or the value:
  `client (task 0.s2) sends book(5,…) on Desk@0#0`. A task has the name of the procedure it was
  started with, the first one is `main`. Then stands what `streamlog run` says of a deadlock: every
  task that remains, what it waits for, and which task could end the wait. With `--moves`, every move
  is printed instead, numbered, as `task <id> <rule> <label>`, with the rules of §3.
- **States up to renaming** (§3.1). Two states that differ only in the identities of their
  tasks, the names allocated, their variables, and in mailboxes and futures that no task can
  reach any more, have the same future, so they are explored once. A server that answers on
  a fresh reply channel every round, or a search `p(x) :- p(x)` that takes a fresh variant at
  every call, comes back to the same state up to renaming, where the states themselves grow
  without end (the specification never deallocates a mailbox or a future). Tasks are numbered
  by age, so two independent spawns made in different orders are kept apart.
- **Runs that never end are fair ones** (§3.7). A cycle of states is a run only if no task
  stays in `run` or `srch` with a step of its own enabled throughout it without ever taking
  one, and no task stays suspended throughout it while R-WAKE for it is enabled somewhere in
  it. So two tasks that pass a ball forever while a third could stop them are not a run that
  never ends: a fair scheduler lets the third act. A receiver that is woken every round and
  loses the message every time is one, since fairness gives waking, not service. The report
  gives a schedule into the cycle and the cycle itself, which repeated is a fair run; its
  moves name each task as it is in the states the cycle passes, which come back up to a
  renaming. (Before `0.1.16`, every cycle of states counted, fair or not, and states were
  compared as they are.)
- **Incomplete explorations.** An exploration that reaches `--max-states` (default
  1,000,000) or fills the memory stops, prints what it found, says that it is incomplete,
  and ends with status 5: a trace, a deadlock or a run that never ends that it found is real,
  but `none` is not concluded. A program in which a task ends in every round, a server that
  spawns a handler per request say, always has infinitely many states: a task that has done
  its work can wait for its R-END while the others go on, so finished tasks pile up in some
  interleavings. Its exploration is incomplete; breadth first, it meets the rounds
  themselves early, and a run that never ends among them is found.

- **More traces than are printed.** The list says so (`(the first 100)`). A run that can show an
  event any number of times before it ends has traces without end, and then the list says it
  whatever `--traces` is. (Before 0.4.20 a few of them were printed as if they were all.) The
  deadlocks, the runs that never end and the exit status are about every run, not only about those
  whose traces are printed.

Options: `--max-states <n>`, `--traces <n>`, the most traces printed (default 100), `--moves`, and
`--no-validate`. Status: 0 if every run ends with `✓` or waits at the end of the input,
without an `err`; 1 if some run deadlocks, emits an `err` or never ends; 5 if the
exploration is incomplete.

**Tests.** `streamlog test <file or directory>…` holds program files to what is written in them,
in comment lines: `% events: <trace>` is an allowed trace, the lines of `--trace` joined by
spaces (several lines allow several traces, and `% events: none` one without an event, of a run
that waits); `% input: <line>` is a line of standard input, in
order; `% expect-error: <text>` says that the program must be rejected with a message containing
the text; `% max-steps: <n>` is the step limit of its reference runs (default 100,000, or
`--max-steps`); `% validate: off` turns off the check of configuration typing in its reference
runs, as `--no-validate` does for every file (`on`, the default, leaves it to the command line).
Such a line begins in the first column with `%`, one space, the word and the colon, exactly so.
An expectation that would not be read fails the file, since a test that passes for want of it proves
nothing (since 0.4.18): a word that is close to one of the five (`% event:`, `% expect-eror:`,
`% Events:`, `% expect:`) or not written so (`%events:`, one with space before it, one after code), a line
that says nothing (`% events:`), `% events:` beside `% expect-error:`, and either of them in a file without an
initial process. The message names the line and what was meant. Every other line that starts
with `%` is a comment. The space around the text after the colon does not count. A trace is
compared as text, so its events stand as `--trace` prints them, with one space between two of
them, and end with the outcome if the run has one. If there are several lines `% expect-error:`,
each text is in some message, and the program is not run. A file with `% events:` runs on the
reference machine round-robin and with `--runs` random schedules (default 3), and on the
parallel runtime `--runs` times each with one worker, four workers, four workers with a quantum
of one, and the default; every run must end with a status from 0 to 4 and show one of the
allowed traces. When all these runs do, the reference machine goes through the other runs of the
file as `streamlog ref explore` does, with the same inputs, up to 5,000 states (`--explore <n>`; 0
leaves it out), and the file fails if one of them shows another trace, a deadlock included, or
never ends. The message shows that trace and, for a deadlock, a shortest way to it. The `ok` line
says how far it went, `every run explored, 312 states` or `5000 states explored, not every run`:
only the first excludes a rare deadlock. The bound counts states and no time, so the verdict is the
same on every machine. A file with none of these lines is only checked. A file without an initial
process, and without an expectation, is a file to include and is skipped (`skip`), since the files that include it check it.
A directory stands for the `.sl` and `.kl1` files below it. `--device <name>` evaluates the
batches of the parallel runs on a device, and `--no-validate` turns off the check of
configuration typing in the reference runs, which takes most of their time on a long search. It
prints `ok` or `FAIL` per file, with the first wrong trace, the allowed ones and the
diagnostics, and a count of the files tested at the end. If the first run takes all its steps, the
others are not made, since they might never end. Status: 0 every file passed, 1 some did
not, 64 usage, 66 a path that does not exist, 69 a device this machine does not have.

**The host of a test** (since 1.0.0-beta.2). A program that includes the module `host` asks for the
time, files and connections (*Services of the host*). In a test, lines of the file say what it finds,
so that every run finds the same, on every machine, and nothing outside the test is read, written or
connected to:

| Line | What it says |
| --- | --- |
| `% host-clock: 1000` | the time at the start, in milliseconds (0 without the line); `1000 to 61000`: and the clock goes no further |
| `% host-args: "one" "two"` | the arguments |
| `% host-env: "NAME" "value"` | an environment variable; without such a line none may be read |
| `% host-seed: 7` | the seed of the random numbers, as `--seed` (1 without the line) |
| `% host-file: "path" "text"` | a file; `"path" failed "not UTF-8"`: one that cannot be used, and why |
| `% host-file-after: "path" "text"` | the file as it must be at the end of every run; `"path" none`: there must be none |
| `% host-client: "127.0.0.1:7000" "sends" "receives"` | a client that connects to the program's listener at this address, sends the first text and finishes; at the end of every run it must have received the second, if there is one |
| `% host-server: "example.org:80" "sends" "receives"` | a server for one connection of the program, likewise; `failed "refused"` after the address: the connection fails so; `late`: it does not answer |

```kl1
% host-file: "notice.txt" "No ferries on Sunday.\n"
% host-clock: 5000
% events: says!"No ferries on Sunday.\n" at!5250 ✓

:- include(host).
:- ext says : ch(string), at : ch(int).

:- proc show(+host::reply).
show(host::text(T)) :- says ! T.
show(_) :- says ! "no notice".

main :-
    host::start(K), host::read_file(K, "notice.txt", Y), show(Y),
    new T : fut(int), host::after(K, 250, T!), wait(T, At), at ! At.
```

- **One such line turns the host of the test on.** What no line gives is not there: another file is
  `"not found"`, another address `"refused"`. Texts are strings as in a program, on one line, with `\n` for
  its end. A line that is not written so fails the file, and so does one in a program without the
  module `host` or without `% events:`.
- **The clock stands still while the program can move.** When everything waits it goes to the next
  timer at once: a time limit of an hour is tested without waiting, and of two timers the
  shorter always comes first. Work therefore takes no time, and a test does not show whether it is done
  before a limit on a real machine. A program that sets one timer after the other for ever needs
  an end, `% host-clock: 0 to 5000`: it then waits when the next timer is later.
- **Files are in memory**, and the program may write everywhere but to a file that `failed`. A directory
  is there if a file lies in it, so a program may write to a directory that a real host would have to have. The
  answers are otherwise those of a real host, in the same words.
- **Connections.** Clients at one address are accepted in the order of their lines. A listener on port 0
  gets the port 49152, the next one 49153, and the client lines give the address as the program
  does, `127.0.0.1:0`. Clients show as `127.0.0.1:50001` and so on, in the order of all
  lines for connections. The other side has sent everything at once: a test does not show what
  happens when a text arrives in parts.
- **The talk with the host is not in the trace** of such a test, so `% events:` has only what
  the program shows; a `caught(…)` of the module stays. Replies come before lines of `% input:`, and both
  before the clock moves.
- The runs on both machines and the exploration each have a host of their own. A fault at the
  end of a run (a file, what a client received, a client or server nobody connected to) fails the
  test with a sentence that says so.

`streamlog --version` prints the version of the build, its stage (`beta` now,
`alpha` while the version began with 0), the commit it was built from, the specification it implements, and the
devices built in, for example:

```text
streamlog 1.0.0-beta.1 (beta), commit 3e815c2, specification v0.13.12
devices built in: cpu, rows, host, cores, metal, opencl, cuda, ane, xpu
```

`streamlog help` prints the usage of every command, status 0; so does `--help` or `-h`
anywhere on the line, also after a command (`streamlog run --help`; since 0.3.0).

### Diagnostics

A message about a program names its file, line and column, `file.kl1:4:29: …`, and shows the
line of the source with a mark under the column:

```text
bad.kl1:4:29: warning: `Z` occurs only once in its clause; write `_` if nothing else needs it, or check its spelling
  4 | likes(X, Y) :- likes(Y, X), Z = 1.
    |                             ^
```

The reader and the front end know the column of what they refuse. A message of the checker
names a place, `clause 2 of p`, `signature of p`, `data t`, `table t`, `procedure q`, `ext c` or
`main`. When it is about one action or atom of a body, it stands at that action or atom,
line and column; the message about the same mistake in the third clause of a clause set
points into that clause:

```text
bad.kl1:5:18: clause 3 of p: the message `M` is not known to be ground (send)
  5 | p(N) :- out ! 1, out ! M.
    |                  ^
```

Otherwise it stands where the place begins: the clause (for an output still unbound when
the body ends, say), the declaration, the initial process. A message about a capability
that two actions use stands at the earlier one. A message about an included file names that file, one about a module of
the library its name in angle brackets, `<listkit>`, and one about a query `<query>`.

**Every error at once.** A program that is refused is told all its errors of one kind
together, not only the first. The first kind are the errors of the text, of names and of
clause sets, in every file of the program: after an error the reading goes on, in the
KL1-flavoured syntax with the next line that begins at the margin or after the next full stop,
in the formal syntax with the next line at the margin that begins an item. When there are none
of these, the checker tells what it finds, one error for each clause, declaration or initial
process. Within these:

- An error that may be the mere consequence of another is not told. If a declaration has an
  error, nothing is said about the items that use its name, and nothing about what uses them in
  turn; if a clause has one, nothing about the other clauses of its procedure. So repairing the
  errors told may bring up more.
- An error in a table's file is told once for each file, with the first cell that is wrong.
- If an include line leads to no file, any name might be declared there, so of the names
  nothing is said, only the errors of the text.
- The command line prints the first 20 errors and says how many there are besides. The server
  (`streamlog mcp`) returns all.

### Embedding

A host in Rust runs programs with the crate **`streamlog-host`** (`crates/streamlog-host`, since `1.0.0-beta.8`), without the line
protocol. It is on [crates.io](https://crates.io/crates/streamlog-host) since `1.0.0-beta.11`: `streamlog-host = "=1.0.0-beta.18"`. The
[pages of the crate](https://docs.rs/streamlog-host) say everything, with examples that are tested; in a clone `cargo doc -p streamlog-host
--open` shows them.

| Type | What it does |
| --- | --- |
| `Program` | `from_file(path)` and `from_text(text, syntax)` read and check a program, or give the messages of the checker, each with its place and excerpt. `start(options)` runs it, `ask(query)` asks it a query (*Queries*). `read`, `read_json` and `to_json` read and write a value at the type of an environment channel, `construct` applies a constructor. `prepare(options)` compiles ahead of the first start |
| `Options` | `workers`, `device`, `max_tasks`, `max_pending`, `budget`, `trace`, `eager`, `serve`, `on_event`. What is not given is the default of `streamlog run` |
| `Run` | `next(timeout)` gives the next event, `events()` all of them until the run is over. `offer(channel, value)` gives an input, `receiving()` says which channels take one now. `stop()`, `resume(steps)`, `report()`, `is_served()`, `is_over()` |
| `Event` | `Output(channel, value)`; `Error(value)` and `Caught(value)`; `Waiting`: nothing moves without an input; `Halted(outcome)`; `Stopped(why)`; `Paused` with a budget, `Input` with `trace`, and `Note` |
| `Answers` | The answers to a query, as an iterator. `search(steps)` looks for the next one for so many steps at most |
| `Value` | From and into `i64`, `String`, `Vec<T>` for lists, `BTreeSet<T>` for sets, `(A, B)` for `pair`; `view()` looks into any other |
| `Services` | What a program that includes the module `host` gets: `clock`, `random` or `seed`, `arguments`, `environment`, `read`, `write`, `listen`, `connect`. All is denied until it is granted, the clock and random numbers too |
| `Error` | Why something was refused |

```rust
use streamlog_host::{Event, Options, Program};

let program = Program::from_file("sum.kl1")?;
let run = program.start(Options::new().workers(8))?;
let mut inputs = [5, 6, 7].into_iter();
for event in run.events() {
    match event {
        Event::Output(channel, value) => println!("{channel}: {value}"),
        Event::Waiting => match inputs.next() {
            Some(n) => run.offer("line", n)?,
            None => run.stop(),
        },
        _ => {}
    }
}
```

- **Every way of waiting.** A host that has nothing else to do loops over `events()`; one that has calls `next` with a time. One with
  a loop of its own, asynchronous for example, gives `on_event` a function that wakes this loop, and then calls `next` without
  waiting until it gives nothing. No library is chosen for it. Threads may share a `Run`: one reads, another offers.
- **An input is taken when a task receives.** `offer` refuses it otherwise, with `Error::NotReceiving`, and nothing changes. It need not
  wait for `Waiting`, but then it must be ready to be refused: a task that `receiving()` has just named may have been removed with its
  group.
- **`Waiting` with a timer running.** `is_served()` says whether a timer or the network can move the run on by itself. A host that has no
  more inputs waits on in that case, and otherwise ends the run.
- **A program is compiled at its first start**, once for each device, whatever the number of runs. The relations of its bulk
  queries are computed then, on the device that the options name.
- **`ask` reads no file.** The query is asked of the program as it was read. A program without an initial process can be asked, and only
  `start` refuses it. A search without an end is bounded with `search(steps)`.

**What is promised.** `streamlog-host` alone is the interface for hosts. From `1.0.0` on it follows semantic versioning; until then a
beta may change it, and the CHANGELOG says so. `crates/streamlog-host/interface.txt` lists all of it, and a test holds the crate
to the list. The other crates are the inside of StreamLog and may change with every version. `streamlog run` is a host of this
kind itself; what it needs beyond the interface, for its reports, is in the module `inside`, which is not promised either.

**A limit on memory** belongs to the process and not to a run, so it is not among the options. A host that wants that of the
command line installs the allocator of `streamlog_memory` (`#[global_allocator] static MEMORY: streamlog_memory::Counting =
streamlog_memory::Counting;`) and calls `streamlog_memory::set_limit(Some(bytes))`: a run then ends with `Stopped(Stop::Limit(_))` when
the memory in use passes seven eighths of the limit (or the point set with `set_soft_limit`), and an allocation that would pass the
limit fails, which aborts the process unless `exit_at_limit` asked for an exit instead. Like all other crates, this one is not
promised.

**Below the interface**, for the tests and tools of this repository: `streamlog_syntax::load_file` and its relatives read a program,
`streamlog_check::elaborate` checks it and expands its notation, `streamlog_pim::load` compiles it, and `streamlog_pim::Machine` runs it under
a `Config`, which also has what only tests set (`jitter`, `record`, `recording`). `streamlog_pim::ControlledRun` is the controlled
harness of §5.1, whose `Batching` says how the requests of `@gpu all` are grouped. Their source describes them. The passes
over a program recurse once per level of its nesting; those named here run on a stack of their own that holds the deepest program the
parsers accept (`streamlog_core::deep`), except `load_with` and the reference machine. Values are walked without recursion
everywhere, whatever their depth.
