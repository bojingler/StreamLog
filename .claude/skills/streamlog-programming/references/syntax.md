# StreamLog concrete syntax, both front-ends

Both syntaxes are read into the same core program, and all checking is done on the
core. A file ending in `.kl1` is KL1-flavoured; any other file is formal. The reference is
`docs/language/syntax.md` of the repository. The language is settled since `1.0.0-beta.1`: a program that is
accepted keeps its meaning in every later version, and that document says what else is promised.

## Contents

- Lexical rules
- Formal syntax (`.sl`)
- KL1-flavoured syntax (`.kl1`)
- Desugaring table
- Implicit variables (KL1)
- Operators, comparisons, conditions, lists
- Patterns, clause sets and `_`
- Included files and the standard library
- Built-ins
- Negation and aggregates
- Ends, capabilities in messages, `on` and groups (v0.13)
- Restrictions
- Values in output, input and tests

## Lexical rules

- Source files are UTF-8, or UTF-16/UTF-32 when they start with a byte order mark (a file
  saved in UTF-16 by an editor reads as written). Invalid bytes are an error with line,
  column and byte. Output is UTF-8.
- Identifiers: a letter or `_`, then letters, digits, `_`, `'`. Unicode letters count
  (`φ`, `r'`), except `ν`, which is the binder keyword. Combining marks are no letters, and
  nothing is normalized.
- Qualified names `ns::name` (no spaces, one `::`). The built-ins live in the reserved
  namespaces `int`, `rat`, `string`, `ord`, `set`, `list`, `option`, `pair`, `ch`, `fut`,
  `prom`, `std`: `int::add`, `ord::lt`; nothing can be declared there. Any other namespace
  is yours: `data geo::shape = geo::dot | geo::line(int)`, `pred lists::len : …`,
  `proc geo::serve : …`. The namespace is spelling only (no scope, no import), so
  `lists::len` and `len` are two predicates. Variables, type parameters, channels and
  futures are never qualified.
- Integers: any size, `18446744073709551616` included. A `-` where a term may begin is a
  sign, and before a numeral it is part of the literal, even with a space: `- 5` is `-5`.
- Rationals: `n/d` as one token, no spaces, `d` not zero: `1/2`, `-7/2`, `4/2` (which is
  the integer `2`, of type `rat`). `1/0` is rejected where it is written. Any other `/`
  is a division: `3 / 4`, `x/2`. Decimals are no literals: write `3/2`, not `1.5`. In the
  formal syntax write `1 . 0`, with a space, to end the process after a number (`1.0` is refused).
  Between a number and a word stands a space: `1 then`; `1then`, `1e5` and `1_000` are refused.
  No leading zeros: `7`, not `007` (an input line `c?007` is refused too).
- Operators: `+ - * /`, `div`, `mod` (not reserved: only operators between two operands),
  comparisons `< =< > >= == \==` and `≤ ≥ ≠`, and `[ ]` for lists.
- Type parameters: `α`, `β` (a lower-case Greek identifier in a type) or `'a`; name-free
  ones `⋄α` or `''a`. `α` and `⋄α` are different parameters: write the mark the same way
  at every occurrence. `''` is the ASCII spelling of `⋄` (`''α` is `⋄α`).
- Strings: double quotes, on one line, escapes `\n \t \r \0 \\ \"` and `\u{…}` (one to six
  hexadecimal digits), no others.
- `%` starts a comment to the end of the line. White space has no meaning, but `p:-int` reads
  `:-`: write `p : -int`.

| Symbol | ASCII | | Symbol | ASCII |
| --- | --- | --- | --- | --- |
| `ν` | `new` | | `−` (mode) | `-` |
| `∃` | `exists` | | `×` | `*` |
| `⟨ ⟩` | `< >` | | `P₀ =` | `main =` or `P0 =` |
| `⋄α` | `''α` | | `≤ ≥ ≠` | `=< >= \==` |
| `⁺ ⁻` (ends) | `^+ ^-` | | `¬` | `not` before a name and `(` |

## Formal syntax (`.sl`)

```
program ::= item*

item    ::= 'data' name [ '(' tparam (',' tparam)* ')' ] '=' alt ('|' alt)*
          | 'ext' name ':' type (',' name ':' type)*
          | 'Ext' ':' name ':' type (',' name ':' type)*
          | 'pred'  name ':' sig
          | 'table' name ':' sig [ ('rows' | 'row') row (',' row)* ] [ source ]
          | 'proc'  name ':' sig
          | name '(' pattern (',' pattern)* ')' ':-' [ guard '|' ] proc   clause
          | ('main' | 'P₀' | 'P0') '=' proc                    initial process

alt     ::= name [ '(' type (',' type)* ')' ]
sig     ::= param ('×' param)*
param   ::= '+' type | '−' type | 'prom' '(' type ')'
type    ::= 'int' | 'rat' | 'string' | tparam | name [ '(' type (',' type)* ')' ]
          | ('ch' | 'snd' | 'rcv') '(' msg ')'                 a channel, its send end, its receive end
          | 'fut' '(' type ')' | 'set' '(' type ')'
msg     ::= type [ ';' 'prom' '(' type ')' (',' 'prom' '(' type ')')* ]   promises in the message
tparam  ::= α | ⋄α | 'a | ''a
row     ::= '(' cell (',' cell)* ')'
cell    ::= a literal, or a constant
source  ::= 'from' string ( 'format' string | 'encoding' string )*
pattern ::= a term without operators
guard   ::= ( '(' '∃' ident ':' type ')' )* cond              procedure clauses only

proc    ::= seq [ '|' proc ]
seq     ::= '0'
          | 'if' cond 'then' seq 'else' seq
          | 'on' chan '(' ident [ ';' ident (',' ident)* ] ')' 'then' seq 'else' seq
          | '(' 'ν' ident ':' msg ',' capacity ')' seq         new channel
          | '(' 'ν' ident ':' type ')' seq                     new future
          | '(' '∃' ident ':' type ')' seq
          | '(' proc ')'
          | action '.' seq

chan    ::= ident [ '⁺' | '⁻' ]                                 a channel, or one of its ends
action  ::= chan '⟨' term [ ';' cap (',' cap)* ] '⟩'           send
          | chan '(' ident [ ';' ident (',' ident)* ] ')'      receive
          | name '(' actual (',' actual)* ')'                  call
          | equation | '(' equation ')'
          | 'wait' ident '(' ident ')'
          | 'spawn' name '(' actual (',' actual)* ')'
          | 'group' cap name '(' actual (',' actual)* ')'      a call in a new group
          | 'once' atom | 'once' '(' cond ')'
          | '¬' query | 'not' call                             a negated call, in a pure clause
equation ::= term '=' term
          | term cmp term                                      a comparison, in a pure clause
          | term '=' [ 'tabled' | '@gpu' ] 'all' '(' term ':' cond ')'
          | term '=' agg '{' [ tvar (',' tvar)* ] '|' query '}'  an aggregate, in a pure clause
          | ident '!' ':=' term | ident ':=' term              bind
agg     ::= 'count' | 'sum' | 'min' | 'max'
tvar    ::= ident ':' type                                    a tuple variable and its type

actual  ::= term | cap
cap     ::= ident '!' | ident                                φ!, or a promise variable
cond    ::= atom ('.' atom)*                                  one atom, or a sequence
atom    ::= query | term cmp term | term '=' term
cmp     ::= '<' | '=<' | '≤' | '>' | '>=' | '≥' | '==' | '\==' | '≠'
query   ::= call | '(' query ')'
call    ::= name '(' term (',' term)* ')'                     of a predicate, a table or a built-in
term    ::= term ('+' | '-') product | product
product ::= product ('*' | '/' | 'div' | 'mod') unary | unary
unary   ::= '-' unary | primary
primary ::= ident | integer | rational | string | name '(' term (',' term)* ')'
          | '{' [ term (',' term)* ] '}'                       a set value
          | '[' [ term (',' term)* [ '|' term ] ] ']'          a list
          | '(' term ')' | '(' term ':' type ')'               a group, a type ascription
```

Notes:

- Variables are not marked. An identifier denotes the innermost binder of that spelling
  (a clause parameter, `∃`, `ν`, the variable of a receive or of a `wait`); otherwise a
  constant, constructor or environment channel. Rebinding a spelling shadows it. In a
  clause head, an identifier is a constant only if one of that spelling is declared: a
  misspelt constant there is a variable and matches everything.
- An action that begins with `(` is an equation, a comparison, a bind or a process in
  parentheses as a whole: write `((x + 1) * 2 = y) . …`. After `once` a parenthesis opens the
  condition. No other action stands in parentheses.
- `f(e, …)` as an action is a receive if `f` is a channel, a procedure call if `f` is a
  `proc`, and a pure call inside a pure clause.
- `φ! := t` binds a future of the scope. Inside a procedure, a promise parameter `u` is
  bound as `u := t`. In a call, `φ!` passes the capability; `u` passes a promise parameter on.
- Pure clause bodies are written like processes, contain only `∃`, equations,
  comparisons and pure calls, and end in `0`.
- `∃` and `ν` binders are parenthesized and scope over the rest of the sequence.
- A table without `rows` and without `from` is empty.
- **Tables read from files.** The `source` is the same in both syntaxes, after the rows
  written. The file's rows and the
  written ones are one set; the path is relative to the declaring file; the file is read
  when the program is loaded, by every command.
  - Format by extension, or `format`: `.tsv`/`.tab` (`"tsv"`: one row per line, cells
    separated by tabs; empty lines and lines starting with `#` skipped; CR LF accepted),
    `.json` (`"json"`: one array of row arrays), `.jsonl`/`.ndjson` (`"jsonl"`: one row
    array per line).
  - Cells by column type. Tab-separated: `int` a numeral (`-7`, any size) or a whole
    decimal (`12.0`), `rat` a numeral, `n/d` or a decimal (`12.50`, `1.5e3`), `string`
    the raw text with `\t`, `\n`, `\r`, `\\`, `\#` escapes, a data type the name of a constant
    (`red`, `geo::north`). JSON: `int` a number whose value is whole, `rat` a number, a
    string `"1/3"` or `{"rat": "1/3"}`, `string` a JSON string, a data type a JSON string naming a constant.
    Decimals are read exactly: `0.1` is 1/10, never a float; exponents within ±10000.
    No other column types.
  - Encoding: a byte order mark decides (UTF-8, UTF-16LE/BE, UTF-32LE/BE), else
    `encoding "utf-8" | "utf-16le" | "utf-16be" | "utf-32le" | "utf-32be"`, else UTF-8.
    Never guessed; invalid bytes are an error at file:line:column, never replaced.
  - `fmt` prints the declaration with `from …`, not the file's rows.
- **Type parameters.** `data tree(α) = leaf | node(tree(α), α, tree(α))` lists its
  parameters. A `pred` or `proc` has the parameters that occur in its signature
  (`pred len : +list(α) × −int`), and its clauses may write those and no others in their
  binders. Inside the clause a parameter is a type of its own: `x = 1` is rejected for
  `x : α`. A parameter that is compared, put in a set or passed to a set built-in must be
  name-free, `⋄α`: `pred same : +⋄α × +⋄α` may call `ord::eq`, `+α × +α` may not. Tables,
  `Ext` channels, the initial process and predicates used by `tabled all` / `@gpu all`
  have no parameters. A recursive call is at the clause's own parameters (permuted is
  fine; `grow(cons(x, nil))` from `grow : +α` is not).
- **The prelude** is in every program: `data list(α) = nil | cons(α, list(α))`,
  `data option(α) = none | some(α)`, `data pair(α, β) = pair(α, β)`. Don't declare these
  names again.
- **Ascription** `(t : τ)` says which type a term has where nothing else does:
  `len((nil : list(int)), n)`, `ord::eq(({} : set(int)), s)`. Every clause and the initial
  process must fix the type of each term; otherwise `streamlog check` reports an *open
  instance* and names the term. A typed variable works as well as an ascription.
- **Integer literals** have the types `int` and `rat`; they are read at `int` unless only
  `rat` fits (`rat::add(q, 1, p)` reads `1` at `rat`). A rational literal is `rat` only:
  `x = 4/2` is rejected for `x : int`.

## KL1-flavoured syntax (`.kl1`)

Variables start with an upper-case letter or `_`; every other identifier is a symbol.
Channels and futures are bound like variables, so their names are capitalized too.
Declarations are directives; every item ends with a full stop.

```
program ::= item*

item    ::= ':-' decl '.'
          | name '(' pattern (',' pattern)* ')' [ ':-' [ cond '|' ] body ] '.'   clause
          | 'main' ':-' body '.'                               initial process

decl    ::= 'data' name [ '(' tparam (',' tparam)* ')' ] '=' alt ('|' alt)*
          | 'ext' name ':' type (',' name ':' type)*
          | 'pred'  name '(' param (',' param)* ')'
          | 'table' name '(' param (',' param)* ')' [ '=' '{' [ row (',' row)* ] '}' ] [ source ]
          | 'proc'  name '(' param (',' param)* ')'

body    ::= seq [ '|' body ]
seq     ::= 'true'
          | 'if' cond 'then' seq 'else' seq
          | 'on' chan '?' recv 'then' seq 'else' seq
          | '(' body ')'
          | 'new' Var ':' 'ch' '(' msg ',' capacity ')' [ ',' seq ]
          | 'new' Var ':' 'fut' '(' type ')' [ ',' seq ]
          | 'exists' Var ':' type [ ',' seq ]
          | goal [ ',' seq ]

goal    ::= chan '!' term                                      send
          | chan '!' '(' term ';' cap (',' cap)* ')'          send, with capabilities
          | chan '?' recv                                      receive
          | Var '!' ':=' term | Var ':=' term                  bind
          | 'wait' '(' Var ',' Var ')'
          | 'spawn' name '(' actual (',' actual)* ')'
          | 'group' cap name '(' actual (',' actual)* ')'      a call in a new group
          | 'once' atom | 'once' '(' cond ')'
          | name '(' actual (',' actual)* ')'                  call
          | term '=' term
          | term cmp term                                      comparison, in a pure clause
          | term '=' [ 'tabled' | '@gpu' ] 'all' '(' term ':' cond ')'
          | '¬' query | 'not' call                             a negated call, in a pure clause
          | term '=' agg '{' [ ktvar (',' ktvar)* ] '|' query '}'   an aggregate, in a pure clause
ktvar   ::= Var [ ':' type ]                                  the type may be left to inference
chan    ::= Var [ '⁺' | '⁻' ] | ident                         a channel, or one of its ends; a channel of 'ext'
recv    ::= Var | '(' Var ';' Var (',' Var)* ')'             with the capabilities of the message
cond    ::= atom (',' atom)*
```

`alt`, `param`, `type`, `msg`, `cap`, `row`, `actual`, `atom`, `cmp`, `query`, `term`, `agg` are as in the
formal syntax, with `-` for the output mode. `if`, `on` and a parenthesized body may follow a comma
and end the sequence they are in: the branches of an `if` or an `on` run to the end of the clause, and nothing can follow `( … | … )`.

## Desugaring

| KL1-flavoured | Formal |
| --- | --- |
| `G₁, G₂, …, Gₙ` | `G₁ . G₂ . … . Gₙ . 0` |
| `true`, or a clause without a body | `0` |
| `C ! t` | `c⟨t⟩` |
| `C ? X` | `c(x)` |
| `wait(F, X)` | `wait φ(x)` |
| `F! := t`, `U := t` | `φ! := t`, `u := t` |
| `new C : ch(τ, κ), …` | `(νc:τ, κ) …` |
| `new F : fut(τ), …` | `(νφ:τ) …` |
| `exists X : τ, …` | `(∃x:τ) …` |
| `( B₁ \| B₂ )` | `( P₁ \| P₂ )` |
| `if q then S₁ else S₂` | `if q then P₁ else P₂` |
| `on C⁻ ? X then S₁ else S₂` | `on c⁻(x) then P₁ else P₂` |
| `C⁺ ! (t ; F!)`, `C⁻ ? (X ; U)` | `c⁺⟨t ; φ!⟩`, `c⁻(x ; u)` |
| `group F! q(…)` | `group φ! q(…)` |
| `:- table t(…) = {rows}.` | `table t : … rows …` |
| `:- table t(…) from "t.tsv".` | `table t : … from "t.tsv"` |
| `not item(X)` | `¬item(x)` |
| `N = count{Y \| move(X, Y)}` | `(n = count{y:node \| move(x, y)})`, the type inferred |

## Implicit variables (KL1)

A variable that no binder introduces is bound by `∃` at the front of its clause body,
in order of first appearance. Binders are: clause parameters, `new`, `exists`, the
variable of `C ? X`, and the variable of `wait(F, X)`. The type is inferred from the
declarations by solving the equations of the whole clause: parameter types of calls and
queries (at a fresh instance of the callee's parameters), constructor argument types, the
payload type of a channel or future, the other side of an equation, the element type
of an `all`, the signatures of built-ins (`set::insert(X, S, T)` gives `X` the
element type of `S`) and ascriptions. An integer literal nothing else fixes is `int`. If
the type is still open (`X = nil` alone), the program is rejected with a request to write
`exists X : τ`. To bind a variable somewhere other than the front of the clause, write
`exists` yourself.

An all form binds only its destination: the variables of its template and query that were
not bound before it are still unbound after it. So two all forms in one clause may use the
same names (`A = all(Y : p(Y)), B = all(Y : q(Y))`); different names are only clearer.

The tuple variables of an aggregate are not implicit variables of the clause: they are
bound in the atom of the aggregate only, and get their types from the atom's signature
(`count{Y | move(X, Y)}` gives `Y : node`). One whose type the atom does not fix is
written with it, `count{Y : node | …}`.

## Operators, comparisons, conditions, lists

The notation is syntax over the built-ins: the checker expands it before the program
runs, and `streamlog fmt <file> --expand` prints the expansion.

| Written | Means |
| --- | --- |
| `a + b`, `a - b`, `a * b`, `-a` | `int::add`/`sub`/`mul` at `int`, `rat::…` at `rat`; `-a` is `0 - a` |
| `a / b` | `rat::div`; `rat` only |
| `a div b`, `a mod b` | `int::div`, `int::mod`; `int` only, floored |
| `a < b`, `a =< b`, `a > b`, `a >= b` | `ord::lt(a, b)`, `ord::le(a, b)`, `ord::lt(b, a)`, `ord::le(b, a)` |
| `a == b`, `a \== b` | `ord::eq(a, b)`, `ord::ne(a, b)` |
| `[]`, `[a, b]`, `[h \| t]`, `[a, b \| t]` | `nil`, `cons(a, cons(b, nil))`, `cons(h, t)`, `cons(a, cons(b, t))` |

- **Types.** Operands and result of an operator have one type, `int` or `rat`, found from
  the operands; literals are `int` where they can be, so `1 + 2` is `int::add` and `1 / 2`
  is `rat::div`. `int` and `rat` never mix: convert with `rat::of_int(n, r)` first.
- **Precedence.** Negation, then `* / div mod`, then `+ -`, all left-associative;
  parentheses group. `x * 3/4` multiplies by the literal `3/4`; `x / 3/4` is rejected
  (write `x / (3/4)` or `x / 3 / 4`).
- **Signs.** `-` after a complete operand is binary (`x -3` is `x - 3`); elsewhere it is a
  sign: `f(-3)`, `out⟨-1⟩`, `{-1, 2}`, `x - -y`.
- **Comparisons** are tests in the canonical order at any name-free type (numbers, strings,
  constructors, sets). Both operands must be ground. They don't chain: `a < b < c` is
  rejected, write two atoms. `==` tests and binds nothing; `=` unifies and binds.
  A comparison stands where a query stands: a pure clause body, after `if` or `once`, in an
  all query. As an action of a process, `<` opens a send (formal ASCII `c<t>`).
- **Conditions.** After `if`, after `once` (in parentheses) and in an all query, write a
  sequence of atoms: calls, comparisons, equations, separated by `.` (formal) or `,`
  (KL1): `if x > 0 . x < 10 then …`, `S = all(Y : edge(X, Y), Y > 3)`,
  `once (X > 0, p(X, Y)), out ! Y`. Variables the condition binds are seen after it, as
  for a single query. Every variable a condition binds must end up ground: `if x = y`
  with both unbound is rejected.
- **Where the calls go.** In a pure clause body, right before the atom. Before a send,
  bind, call, spawn or equation in a process: in `once`s before it, so `out⟨x div 0⟩`
  fails the task. In a query position (`if`, `once`, all): inside the query, so
  `if x div y > 0 then … else …` takes *else* when `y = 0`, and `all(z : p(x div y, z))`
  is `{}`. Inside the query, a sequence or a query with calls becomes a generated
  predicate (`main_if1`, `loop_all2`, …), which `fmt --expand` shows and messages name.
  Exception: `+ - *` on operands ground before the form are computed before it.
- **Not allowed** in a clause head, a set value `{…}`, a table row, the template or
  destination of an all form: compute the value first, into a variable.

## Patterns, clause sets and `_`

Notation too: `streamlog fmt <file> --expand` shows the equations and `if`s it stands for.

- **Patterns.** A head argument may be any term without operators: `len([_ | T], N)`,
  `app([H | T], M, [H | U])`, `code(1/2, "half", -1)`, `d(num(_), num(0))`. Each becomes
  an equation at the front of the body, inputs first, so a call whose input does not match
  fails at once. An output pattern whose variables the inputs do not ground is equated
  once more at the end (the mode rules need it; no answer changes). A variable twice in a
  head is an equation between the two places: between two inputs it tests equality,
  `nation_of(H, H, _, _, _, _, english)`; between an input and an output it binds the
  output, `qsort([], Acc, Acc)`. In the formal syntax too, the variables of head patterns
  are bound by the head and get no `∃`, those of output patterns included. Literals compare by value
  (`2/2` is `1`). A set in a head must be a value, `{1, 2}`; one with a variable is
  rejected. Answer order is the textual order of the clauses, as always.
- **Clause sets.** A `proc` may have several clauses, standing together. The first whose
  patterns match and whose guard holds is taken, and commits:

  ```text
  serve(deposit(N), In, B) :- account(In, B + N).
  serve(withdraw(N, C), In, B) :- N =< B | C ! paid(B - N), account(In, B - N).
  serve(withdraw(_, C), In, B) :- C ! refused(B), account(In, B).
  serve(close, _, _).
  ```

  Patterns only at `+` value parameters. A guard is a condition as after `if`, ended by
  `|`; in the formal syntax its new variables get binders first:
  `show(rect(w, h)) :- (∃d:int) bigger(w, h, d) | out⟨d⟩ . 0`. Its first answer binds its
  variables for the body. The clauses must **cover every value** (the checker names a
  missing case, `q(ping, _)`), the **last clause has no guard**, and **every clause must be
  reachable** (`q(2/2)` after `q(1)` at `rat` is not). A guarded clause, or one with a
  variable twice in its head, covers nothing in the coverage check, so end a clause set
  with a clause of variables. Pure clauses have no guards: put the test first in the body.
- **The guard bar.** In the formal syntax `x < y | …` is a guard and `x<y> . …` a send;
  the parser decides by looking for a `|` outside brackets before the clause ends.
- **`_`** is a fresh variable at each occurrence, for a value nothing else needs:
  `wait(F, _)`, `inp(_)`, `[_ | T]`. Not at an output or promise parameter, and never after
  `∃`/`exists`. A name starting with `_` (`_Rest`) is an ordinary variable.
- **Warnings.** `streamlog check` warns, on standard error, about a named variable that
  occurs once in its clause: write `_`, or fix the spelling. The program is still accepted
  (status 0). Names starting with `_` are not warned about.
- **Lists.** Input lines may use list notation (`inl?[1,2]`); outputs write constructors,
  `cons(1,cons(2,nil))`. `([] : list(int))` is an ascription like `(nil : list(int))`.

## Included files and the standard library

| KL1-flavoured | Formal | Means |
| --- | --- | --- |
| `:- include("shapes.kl1").` | `include "shapes.sl"` | a file, relative to the directory of the including file |
| `:- include(listkit).` | `include listkit` | a module of the standard library |

- The program is the file you give the command and every file it includes, transitively;
  each file is read once, so including a file twice, or two files including each other, is
  fine. Each file keeps its own syntax: a `.kl1` file may include a `.sl` file.
- Every data type, constructor, channel, table, predicate and procedure is declared in one
  file; its clauses stand in that file; `main` stands in the file you run. Names are shared
  across all files, in both directions.
- A file without `main` is a file to include: `streamlog test` skips it, and `streamlog
  check` refuses it on its own (`the program has no initial process`).
- `streamlog fmt` prints the file you give it, with its include lines; `fmt --expand`
  prints the whole program.
- `include` is a reserved word.

The library with its modes (`α` any type, `''a` a name-free one, compared in the order
`≺`; the StreamLog repository's `docs/reference/standard-library.md`, *The standard library*, has every edge case). Every name carries its
module's namespace, `listkit::append`. To see what a predicate answers, ask it in a file
that includes its module: `streamlog query f.kl1 'numkit::numlist(1, 3, L)'` prints
`L = cons(1,cons(2,cons(3,nil)))`.

| Module | Predicates |
| --- | --- |
| `listkit` | `length(+list(α), −int)`, `append(+, +, −)`, `reverse(+, −)`, `nth(+int, +list(α), −α)` (from 0; fails past the end), `last(+, −)` (fails on `[]`), `take(+int, +, −)`, `drop(+int, +, −)` (both total), `elem(−α, +list(α))`*, `select(−α, +list(α), −list(α))`*, `permutation(+, −)`*, `split(−prefix, −suffix, +list)`*, `zip(+list(α), +list(β), −list(pair(α, β)))` (fails on unequal lengths), `concat(+list(list(α)), −list(α))`, `sum(+list(int), −int)`, `rat_sum`, `msort(+list(''a), −list(''a))` (duplicates kept), `to_set(+list(''a), −set(''a))`, `max(+list(''a), −''a)`, `min` (fail on `[]`) |
| `mapkit` | maps are `set(pair(''k, ''v))`, `{}` empty: `get(+k, +map, −v)` (fails when absent), `has(+k, +map)`, `put(+k, +v, +map, −map)` (replaces), `del(+k, +map, −map)`, `keys(+map, −set(k))`, `values(+map, −list(v))` (in key order), `of_list(+list(pair(k, v)), −map)` (a later pair wins), `put_all(+list(pair(k, v)), +map, −map)` |
| `numkit` | `between(+lo, +hi, −int)`* (both ends included, ascending), `numlist(+lo, +hi, −list(int))` (both ends included; `[]` when `lo > hi`), `abs(+, −)`, `rat_abs`, `sign(+, −int)`, `rat_sign`, `min(+''a, +''a, −''a)`, `max`, `gcd(+, +, −)` (`gcd(0, 0)` is 0), `lcm`, `pow(+base, +exp, −)` (`pow(0, 0)` is 1; fails for a negative exponent), `isqrt(+, −)`, `divides(+d, +n)` (`d` divides `n`), `even(+)`, `odd(+)`, `rat_ceiling(+rat, −int)` |
| `textkit` | text, by position from 0: `codes(+string, −list(int))`, `of_codes(+list(int), −string)`, `concat(+list(string), −string)`, `join(+list(string), +between, −string)`, `find(+text, +part, −int)`* (every position, overlapping ones too), `contains(+text, +part)`, `starts_with(+text, +part)`, `ends_with(+text, +part)`, `cut(+text, +part, −before, −after)` (at the first one; fails when there is none), `split(+text, +part, −list(string))` (one piece more than parts; fails for `""`), `replace(+text, +part, +by, −string)`, `lines(+, −list(string))` (without their ends, LF or CR LF; no empty last line), `words(+, −list(string))`, `trim(+, −)` (blanks are the characters 9–13 and 32) |
| `host` | the clock, timers, random numbers, arguments, environment variables and files, as procedures: next section |

`*` marks the predicates that **enumerate**: one answer per solution, in order, so `once`
takes the first and `all` collects them. The others have at most one answer (`mapkit::get` if the map was made by the module: a
set written by hand may have a key twice), and every search ends.

**These names are all a program may use of a module it includes** (since 0.4.13). The module's own
helpers and the constructors of `host::message` and `host::order` are refused (`is not a public name of
the module`), so are declarations in the module's namespace (`listkit::mine`), and `host_out ! …` or
`host_in ? …` in the program: they appear in `% events:` and `% input:` lines only. Put helpers of your own
in a namespace of your own.

**`host::reply` is an open type**: later versions may add cases. End a clause set over it with a clause
that has a variable there, even after all cases of today; the checker asks for it. `host::link` is closed:
`host::link(E, address)` and `host::no_link(why)` are all there is.

### The module `host`

`:- include(host).`, start the server once, `host::start(K)`, and pass `K` to every task that
asks: its type is `snd(host::message)`, so a parameter is `+snd(host::message)`. How `run`
answers, and the options that grant access, are in streamlog-run-and-test.

| Procedure | Does |
| --- | --- |
| `host::start(−snd(host::message))` | starts the server, which ends when no task holds `K` any more |
| `host::now(+K, −int)` | the time in milliseconds since 1970 |
| `host::after(+K, +ms, prom(int))` | waits at least `ms` milliseconds, then binds the promise to the time it fired, on the clock of `now`; `spawn` it if something else goes on meanwhile |
| `host::alarm(+K, +ms, +name, prom(host::reply))` | a timer with a name: `host::fired(t)`, or `host::cancelled` as soon as it is cancelled; `spawn` it |
| `host::cancel(+K, +name)` | cancels every timer of that name that has not fired; none is no error |
| `host::random(+K, +n, −int)` | an integer from 0 to `n − 1` |
| `host::args(+K, −list(string))` | the arguments after `--` |
| `host::env(+K, +name, −host::reply)` | `host::text(v)`, `host::unset`, or `host::failed(why)` |
| `host::read_file(+K, +path, −host::reply)` | the whole text, UTF-8: `host::text(s)`, or `host::failed(why)` |
| `host::write_file(+K, +path, +text, −host::reply)`, `host::append_file` | `host::done`, or `host::failed(why)` |
| `host::list_dir(+K, +path, −host::reply)` | `host::strings(names)`, sorted, or `host::failed(why)` |
| `host::listen(+K, +address, −host::link)` | a TCP listener on `"127.0.0.1:7000"` (port 0: the system chooses): `host::link(L, address)`, or `host::no_link(why)` with a `host::reply` |
| `host::connect(+K, +address, +ms, −host::link)` | a TCP connection to `"host:port"`: `host::link(C, address)` or `host::no_link(why)` |
| `host::accept(+L, +ms, −host::link)` | the next connection to a listener, the same way |
| `host::receive(+C, +ms, −host::reply)`, `host::receive_line` | what has come, or the next line without its end: `host::text(s)`, `host::ended`, `host::late`, or `host::failed(why)` |
| `host::send(+C, +text, +ms, −host::reply)`, `host::send_line` | `host::done`, `host::late`, or `host::failed(why)` |
| `host::finish(+C, −host::reply)` | nothing more will be sent; receiving goes on |

`L` and `C` have the type `snd(host::order)`. There is no close: a listener or connection is
closed when no task holds it any more. Idiom 16 is a server.

- **`ms` counts from the call**, 0 for no limit. For `receive_line` it is the time for the whole
  line: a client that sends a character now and then, and never ends its line, is `host::late`
  too. To end a client only when it is silent, call `host::receive`, whose limit starts again
  with each piece, and cut the lines yourself (idiom 19). `host::late` loses nothing: what has
  come is there for the next call.
- **Lines** end with `\n` or `\r\n`, taken off both. The last one may have no end: it comes as
  `host::text(s)`, and then `host::ended`. One of more than 65,536 characters is
  `host::failed("line too long")`, and nothing more can be received there; the same goes for bytes that
  are not text, `host::failed("not UTF-8")`. `host::receive` never cuts a character in two.
- **Why there is no link**: `host::failed("not allowed")` without the grant,
  `host::failed("address in use")`, `host::failed("refused")`, `host::late`. A run that ends for
  such a reason ends with status 0, so show it. `host::accept` with no limit waits for the next connection
  and gives no link only if the system reports an error, so a server may ask again at once.

A test writes the requests as they stand in the trace, numbered from 0,
`host_out!host::req(0,host::read("note.txt"))`:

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

The replies are the values of `host::reply` above, with `host::time(t)` for `now`,
`host::fired(t)` for a timer, `host::number(x)` for `random`, `host::strings(l)` for `args`, and
`host::opened(address)` for a link.

A clock that ticks without drift asks for the time left until the next tick is due, not for a
fixed pause after the last one.

## Built-ins

Called like pure predicates: in a clause body, or as the query of `once`, `if`, `all`.
`+` arguments must be ground; `⋄α` is any name-free type: no `ch`, `fut` or unrestricted
parameter in it.

| Built-in | Signature | Holds when |
| --- | --- | --- |
| `member(x, s)` | `−⋄α × +set(⋄α)` | `x` is an element of `s`; one answer per element, in canonical order |
| `int::add(a, b, c)`, `int::sub`, `int::mul` | `+int × +int × −int` | `c` is `a + b`, `a − b`, `a · b` |
| `int::div(a, b, q)`, `int::mod(a, b, r)` | `+int × +int × −int` | `b ≠ 0`; floored: `int::div(-7, 2, q)` gives `-4`, `int::mod(-7, 2, r)` gives `1` |
| `rat::add(p, q, r)`, `rat::sub`, `rat::mul` | `+rat × +rat × −rat` | exact `p + q`, `p − q`, `p · q` |
| `rat::div(p, q, r)` | `+rat × +rat × −rat` | `q ≠ 0`; `r` is `p / q` |
| `rat::make(n, d, q)` | `+int × +int × −rat` | `d ≠ 0`; `q` is `n / d` in lowest terms (`rat::make(2, 4, q)` gives `1/2`) |
| `rat::num(q, n)`, `rat::den(q, d)` | `+rat × −int` | numerator and positive denominator in lowest terms |
| `rat::of_int(n, q)`, `rat::floor(q, n)` | `+int × −rat`, `+rat × −int` | `q` is `n`; `n` is the greatest integer `≤ q` |
| `ord::lt(a, b)`, `ord::le`, `ord::eq`, `ord::ne` | `+⋄α × +⋄α` | `<`, `≤`, `=`, `≠` in the canonical order |
| `string::length(s, n)` | `+string × −int` | `n` is the number of characters (Unicode scalar values) |
| `string::concat(s, t, u)` | `+string × +string × −string` | `u` is `s` then `t` |
| `string::slice(s, i, n, t)` | `+string × +int × +int × −string` | `t` is the `n` characters of `s` from position `i` (from 0), all present |
| `string::code(s, i, n)` | `+string × +int × −int` | `n` is the number of the character at position `i`; `textkit::codes` gives the numbers of a whole text as a list. Until `1.0.0-beta.16` it counts from the front, so going through a long text this way takes quadratic time there |
| `string::of_code(n, s)` | `+int × −string` | `s` is the one character numbered `n` |
| `string::of_int(n, s)`, `string::to_int(s, n)` | `+int × −string`, `+string × −int` | `s` is a decimal numeral of `n`; `to_int` accepts `-`, leading zeros and `-0` |
| `set::insert(x, s, t)` | `+⋄α × +set(⋄α) × −set(⋄α)` | `t` is `s` with `x` |
| `set::union(s, t, u)`, `set::inter`, `set::diff` | `+set(⋄α) × +set(⋄α) × −set(⋄α)` | `u` is `s ∪ t`, `s ∩ t`, `s ∖ t` |
| `set::card(s, n)` | `+set(⋄α) × −int` | `n` is the number of elements |
| `set::min(s, x)`, `set::max(s, x)` | `+set(⋄α) × −⋄α` | `s` is not empty; least or greatest element |
| `set::to_list(s, l)` | `+set(⋄α) × −list(⋄α)` | `l` holds the elements in canonical order; folds go over `l` |

A call without an answer fails its branch: there is no error value. In a predicate that
`tabled all` or `@gpu all` evaluates (specification v0.12, §3.6), the tests (`ord::`,
comparisons) may stand in any clause; the built-ins that compute a value between `int`,
`rat` and `string` (`int::add`, `X + 1`, `rat::div`, `string::concat`, …) only in a
predicate outside recursion, since a recursive group that creates values could grow without
end; `member` only on a relation parameter `+set(ρ)`; the built-ins over sets and lists not
at all. The devices compute the integer ones themselves; the CPU computes the others when
the program is loaded.

## Negation and aggregates

Specification v0.12. Both stand in the body of a pure clause only, not in a process and not
in the condition of `if`, `once` or an all form: give the question a predicate of its own.

| | Formal | KL1 |
| --- | --- | --- |
| negated call | `¬item(x)`, ASCII `not item(x)` | `not item(X)` |
| count | `(n = count{y:node \| move(x, y)})` | `N = count{Y \| move(X, Y)}` |
| several tuple variables | `(n = count{x:p, y:p, z:p \| tri(x, y, z)})` | `N = count{X, Y, Z \| tri(X, Y, Z)}` |
| sum, least, greatest | `(s = sum{w:int, x:node \| cost(x, w)})` | `S = sum{W, X \| cost(X, W)}`, `M = max{W \| cost(X, W)}` |
| no tuple variable | `(n = count{\| item(1)})` | `N = count{\| item(1)}` (1 or 0) |

- **A negated call** holds when the call has no answer. Every argument must be ground before
  it, and it binds nothing.
- **An aggregate** binds its destination to a value over the answers of its atom for one
  *group*: the atom's variables that are not tuple variables, which must be ground before
  it. Tuple variables stand at output positions of the atom. `count` counts tuples; `sum`,
  `min` and `max` take the first tuple variable's values (`sum` at `int` or `rat`). The
  answers form a *set of tuples*: two answers with the same first value and different other
  tuple variables count twice, the same tuple from two derivations once.
- **A group with no answers.** `count` gives `0`, `sum` gives `0`; `min` and `max` have no
  value, and the clause fails for that group, as a built-in without an answer does. So a
  clause that should give `0` for every member of a set binds the group with another atom
  first, `reads(U, N) :- users(U), N = count{R | allowed(U, "read", R)}.`, and a clause over
  `min` or `max` gives no row for an empty group; add a clause with a negated call if a row
  is wanted there.
- **Stratification.** A clause may not use a predicate of its own recursive group under
  `not` or in an aggregate.
- `not`, `count`, `sum`, `min` and `max` are not reserved: `not` is the negation only where
  a goal begins and a name and `(` follow it, and the four words are aggregates only right
  after `T =` and before `{`.

[idioms.md](idioms.md), idiom 14, is a complete program with both, in the formal syntax.

## Ends, capabilities in messages, `on` and groups

Specification v0.13. `streamlog check` accepts and rejects these forms as the
specification says, and both machines run them: `streamlog run`, and `streamlog ref run`
and `ref explore` to see every interleaving. On `streamlog run`, a program whose initial
process can reach an end or a capability in a message makes every step a little slower,
because the runtime keeps track of who holds which end; a program without them runs as
before.

| | Formal | KL1 |
| --- | --- | --- |
| send end, receive end | `c⁺`, `c⁻` (ASCII `c^+`, `c^-`) | `C⁺`, `C⁻` (ASCII `C^+`, `C^-`) |
| their types | `snd(int)`, `rcv(int)` | the same |
| a message that carries a promise | `(νc:int ; prom(int), 1)` | `new C : ch(int ; prom(int), 1)` |
| send it, receive it | `c⁺⟨0 ; φ!⟩`, `c⁻(x ; u)` | `C⁺ ! (0 ; F!)`, `C⁻ ? (X ; U)` |
| receive or see the end | `on c⁻(x) then P else Q` | `on C⁻ ? X then S₁ else S₂` |
| a call in a new group | `(νφ:std::outcome) group φ! q(1) . wait φ(o) . …` | `new F : fut(std::outcome), group F! q(1), wait(F, O), …` |

- **Ends.** Only a channel bound by `ν` has ends; a channel of `Ext` and a variable have
  none. Hand a producer `c⁺` and a consumer `c⁻`: then the channel closes when no task
  can reach a send end any more, and `on` sees the end of the stream, after the messages
  still in the mailbox. A task holds an end as long as what is left of its body names it,
  or a value it holds contains it: a creator that never mentions `c` again does not keep it
  open. A plain receive `c⁻(x)` at the end of the stream is `err(closed)`. Ends are values:
  they may stand in parameters (`+snd(int)`), in messages and in the arguments of a `data`
  type (`subscribe(string, snd(int))`). A channel used through its one name `c` holds both
  ends, so whoever holds it keeps it open.
- **When nobody can receive any more**, a send is `err(closed)`, and a sender that was
  waiting at the full mailbox fails too. But a message that went into the mailbox before the
  last receiver left is lost without an error. So how many sends fail depends on the
  capacity and the schedule; with a capacity of 1 a reader that takes one message and leaves
  lets exactly one more send through.
- **No subtyping.** A send takes `ch(μ)` or `snd(μ)`, a receive `ch(μ)` or `rcv(μ)`; where
  `snd(int)` is wanted, pass `c⁺`, not `c` (`proc prod : +snd(int)`, `spawn prod(c⁺)`).
- **Capabilities in messages move.** `c⟨0 ; φ!⟩` gives `φ!` away: binding it afterwards is
  rejected. `c(x ; u)` receives it as the promise variable `u`, which must be used exactly
  once on every path; in `on`, the else-branch has no `u`.
- **Groups.** `group φ! q(…)` moves `φ!` to the group, which binds `φ` to `std::done` or
  `std::failed(e)` when its last member has gone; the maker keeps `φ` and waits on it. A
  failure inside the group is caught there and does not make the run end with errors; it
  shows as `caught(e)`. Tasks that a member spawns are members too. Read the outcome like
  any value: `once kept(O, …)`, or a clause set with the patterns `std::done` and
  `std::failed(E)` (`references/idioms.md`, section 15, has whole programs).
- The prelude has two more types, `std::error` (`std::fail`, `std::poisoned(e)`,
  `std::closed`, `std::dropped`, `std::aborted`) and `std::outcome` (`std::done`,
  `std::failed(e)`). Their names are qualified, so `done` and `failed` stay free.
- `on` and `group` are not reserved: `on` is the conditional receive only where a process
  begins and a name follows it, `group` only where an action begins and a name follows it.

## Restrictions

- Reserved words: `member tup all tabled once if then else wait spawn new exists data ext
  Ext pred table proc rows row main include`. No later version adds one.
- The names of the built-in types, `int rat string set ch snd rcv fut prom`, are not data
  types you declare. As names of predicates, procedures, constants, variables and channels
  they are free (since 0.4.12).
- Prelude names: `list option pair std::error std::outcome` are not data types you
  declare, and `nil cons none some pair` and the `std::` constructors are not constants,
  constructors, predicates or procedures you declare.
- A spelling is at most one of: constructor, environment channel, pure predicate,
  procedure. Binders cannot reuse those spellings. The name of a data type may be used for
  one of them too: `:- data tree = leaf.` with `:- ext tree : ch(tree).`
- Predicates and procedures have at least one parameter. Constants are written without
  parentheses.
- Base types: `int` (no size limit), `rat` (exact rationals; the integers are among its
  values), `string` (not Unicode-normalized). Set element types are name-free: no `ch`,
  `fut` or unrestricted parameter `α`.
- A set written in a program holds values only: `{1, x}` is rejected; use
  `set::insert(x, {1}, s)`.
- Exactly one initial process. Mailbox capacity at least 1.

## Values in output, input and tests

A value is an integer, a rational, a string, a constant, a constructor applied to values,
or a set `{v₁,…,vₙ}`. Output is canonical: no spaces outside strings (a string keeps its own,
`pair("Web Shop",1)`, in output and in `% events:` lines alike), set elements in canonical order without
duplicates (`pair(42,done)`, `{b,c,d}`), rationals in lowest terms with the sign in front
(`-1/2`), and an integer value written as an integer on a `rat` channel too (`2`). The
canonical order is numeric for `int` and `rat` together, code-point lexicographic for
`string`, declaration order of constructors for data types (`nil` before `cons`), then
arguments left to right. On input a set may be written in any order and with duplicates;
a `rat` channel takes `4/2` or `2`, an `int` channel only `2`. A list may be written
`[1,2,3]` on input; output writes `cons(1,cons(2,cons(3,nil)))`.
