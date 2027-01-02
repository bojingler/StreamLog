# Concrete syntax

The specification defines the abstract syntax of StreamLog (§1) and leaves open how a program is written in a file. This page settles it for this
implementation. It adds nothing to the language: every construct below stands for a construct of §1, and the specification remains the authority on
what it means. Since Beta (`1.0.0-beta.1`) this page is normative, as the pages of [`docs/reference/`](../reference/) are that say how a program is
connected to the outside ([*What is normative, and what is promised*](../reference/compatibility.md)).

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
include modules of a standard library (*Included files*, [*The standard library*](../reference/standard-library.md#the-standard-library)). `streamlog
query` asks a program pure queries and prints their answers ([*Queries*](../reference/queries.md#queries)).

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
  U+2029 and U+FEFF, and with every other character as it is. Since v0.13.16 the specification fixes this
  form (§1.2), and the form of sets: `{1,2,3}`, in ascending order and without spaces.
- `%` starts a comment that runs to the end of the line. Some comments speak to the tools:
  `% events:` and the others of `streamlog test` ([*Tests*](../reference/testing.md#tests)).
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
  pays, `docs/implementation/device-contract.md`, *Instances*).
  `streamlog explain` shows the derivations of their answers (0.2.27, [*Explanations*](../reference/queries.md#explanations));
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
  `from "edges.tsv"` after its rows ([*Tables read from files*](../reference/files.md#tables-read-from-files)); `format` and `encoding` may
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
run shows ([*Tests*](../reference/testing.md#tests)); the tests of StreamLog run all of them, and hold this document and the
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
  refused, in a program and in an input line. `-0` is `0`. The cells of a table file ([*Formats*](../reference/files.md#formats)) and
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
- **A data type has at least one constructor or constant.** The grammar of §1.2 gives no lower bound; this syntax does.
- **The constants in the rows of a table have no ascription**: `{(2)}` and not `{((2 : rat))}`. The types of the columns
  stand beside them, and `2` is a number of a column of type `rat` as it is.
- **Where a channel or a future stands, a name or a variable stands** (§1.5), without an ascription: `out⟨1⟩`, and not
  `(out : ch(int))⟨1⟩`.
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
| open TCP connections, unless `--max-connections` says another number | 256 | [*TCP*](../reference/host-protocol.md#tcp) |
| memory, unless `--max-memory` says another number | four fifths of the machine's, or of the container's; for `mcp` 2,048 MiB if that is less | resource stop |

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
(§1.2; [*Values*](../reference/host-protocol.md#values)), `outl!cons(1,cons(2,cons(3,nil)))`.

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
  over an **open type** of a library module, `host::reply` ([*The standard library*](../reference/standard-library.md#the-standard-library)): the module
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

**In a host.** `Program::from_file` of the crate `streamlog-host` ([Embedding](../integrations/rust.md)) resolves the include lines of a
file; `Program::from_text` takes a text without a file, which may include modules of the library and no files.
