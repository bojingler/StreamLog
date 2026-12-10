# StreamLog concrete syntax, both front-ends

Both syntaxes are read into the same core program, and all checking is done on the
core. A file ending in `.kl1` is KL1-flavoured; any other file is formal.

## Contents

- Lexical rules
- Formal syntax (`.sl`)
- KL1-flavoured syntax (`.kl1`)
- Desugaring table
- Implicit variables (KL1)
- Built-ins
- Restrictions
- Values in output, input and tests

## Lexical rules

- Identifiers: a letter or `_`, then letters, digits, `_`, `'`. Unicode letters count
  (`φ`, `r'`), except `ν`, which is the binder keyword.
- Qualified names `ns::name` (no spaces) name built-ins: `int::add`, `ord::lt`. That form is
  reserved: you cannot declare, bind or call one that is not built in.
- Integers: any size, `18446744073709551616` included. `-5` where a term is expected.
- Strings: double quotes, escapes `\n \t \\ \"`.
- `%` starts a comment to the end of the line. White space has no meaning.

| Symbol | ASCII | | Symbol | ASCII |
| --- | --- | --- | --- | --- |
| `ν` | `new` | | `−` (mode) | `-` |
| `∃` | `exists` | | `×` | `*` |
| `⟨ ⟩` | `< >` | | `P₀ =` | `main =` or `P0 =` |

## Formal syntax (`.sl`)

```
program ::= item*

item    ::= 'data' name '=' alt ('|' alt)*
          | 'ext' name ':' type (',' name ':' type)*
          | 'Ext' ':' name ':' type (',' name ':' type)*
          | 'pred'  name ':' sig
          | 'table' name ':' sig [ ('rows' | 'row') row (',' row)* ]
          | 'proc'  name ':' sig
          | name '(' ident (',' ident)* ')' ':-' proc          clause
          | ('main' | 'P₀' | 'P0') '=' proc                    initial process

alt     ::= name [ '(' type (',' type)* ')' ]
sig     ::= param ('×' param)*
param   ::= '+' type | '−' type | 'prom' '(' type ')'
type    ::= 'int' | 'string' | name | 'ch' '(' type ')' | 'fut' '(' type ')' | 'set' '(' type ')'
row     ::= '(' term (',' term)* ')'

proc    ::= seq [ '|' proc ]
seq     ::= '0'
          | 'if' query 'then' seq 'else' seq
          | '(' 'ν' ident ':' type ',' capacity ')' seq        new channel
          | '(' 'ν' ident ':' type ')' seq                     new future
          | '(' '∃' ident ':' type ')' seq
          | '(' proc ')'
          | action '.' seq

action  ::= ident '⟨' term '⟩'                                 send
          | ident '(' actual (',' actual)* ')'                 receive, or call
          | equation | '(' equation ')'
          | 'wait' ident '(' ident ')'
          | 'spawn' name '(' actual (',' actual)* ')'
          | 'once' query
equation ::= term '=' term
          | term '=' [ 'tabled' | '@gpu' ] 'all' '(' term ':' query ')'
          | ident '!' ':=' term | ident ':=' term              bind

actual  ::= term | ident '!'
query   ::= (name | qname) '(' term (',' term)* ')'
qname   ::= ident '::' ident                                  a built-in
term    ::= ident | integer | string | name '(' term (',' term)* ')'
          | '{' [ term (',' term)* ] '}'                       a set value
```

Notes:

- Variables are not marked. An identifier denotes the innermost binder of that spelling
  (a clause parameter, `∃`, `ν`, the variable of a receive or of a `wait`); otherwise a
  constant, constructor or environment channel. Rebinding a spelling shadows it.
- `f(e, …)` as an action is a receive if `f` is a channel, a procedure call if `f` is a
  `proc`, and a pure call inside a pure clause.
- `φ! := t` binds a future of the scope. Inside a procedure, a promise parameter `u` is
  bound as `u := t`. In a call, `φ!` passes the capability; `u` passes a promise parameter on.
- Pure clause bodies are written like processes, contain only `∃`, equations and pure
  calls, and end in `0`.
- `∃` and `ν` binders are parenthesized and scope over the rest of the sequence.
- A table without `rows` is empty.

## KL1-flavoured syntax (`.kl1`)

Variables start with an upper-case letter or `_`; every other identifier is a symbol.
Channels and futures are bound like variables, so their names are capitalized too.
Declarations are directives; every item ends with a full stop.

```
program ::= item*

item    ::= ':-' decl '.'
          | name '(' Var (',' Var)* ')' [ ':-' body ] '.'      clause
          | 'main' ':-' body '.'                               initial process

decl    ::= 'data' name '=' alt ('|' alt)*
          | 'ext' name ':' type (',' name ':' type)*
          | 'pred'  name '(' param (',' param)* ')'
          | 'table' name '(' param (',' param)* ')' [ '=' '{' [ row (',' row)* ] '}' ]
          | 'proc'  name '(' param (',' param)* ')'

body    ::= seq [ '|' body ]
seq     ::= 'true'
          | 'if' query 'then' seq 'else' seq
          | '(' body ')'
          | 'new' Var ':' 'ch' '(' type ',' capacity ')' [ ',' seq ]
          | 'new' Var ':' 'fut' '(' type ')' [ ',' seq ]
          | 'exists' Var ':' type [ ',' seq ]
          | goal [ ',' seq ]

goal    ::= chan '!' term                                      send
          | chan '?' Var                                       receive
          | Var '!' ':=' term | Var ':=' term                  bind
          | 'wait' '(' Var ',' Var ')'
          | 'spawn' name '(' actual (',' actual)* ')'
          | 'once' query
          | name '(' actual (',' actual)* ')'                  call
          | term '=' term
          | term '=' [ 'tabled' | '@gpu' ] 'all' '(' term ':' query ')'
```

`alt`, `param`, `type`, `row`, `actual`, `query`, `term` are as in the formal syntax, with
`-` for the output mode. `if` and a parenthesized body end the sequence they are in: the
branches of an `if` run to the end of the clause, and nothing can follow `( … | … )`.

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
| `:- table t(…) = {rows}.` | `table t : … rows …` |

## Implicit variables (KL1)

A variable that no binder introduces is bound by `∃` at the front of its clause body,
in order of first appearance. Binders are: clause parameters, `new`, `exists`, the
variable of `C ? X`, and the variable of `wait(F, X)`. The type is inferred from the
declarations: parameter types of calls and queries, constructor argument types, the
payload type of a channel or future, the other side of an equation, the element type
of an `all`, and the signatures of built-ins (`set::insert(X, S, T)` gives `X` the
element type of `S`). If nothing determines it, the program is rejected with a request to
write `exists X : τ`. To bind a variable somewhere other than the front of the clause, write
`exists` yourself.

## Built-ins

Called like pure predicates: in a clause body, or as the query of `once`, `if`, `all`.
`+` arguments must be ground; `α` is any type without `ch` or `fut` in it.

| Built-in | Signature | Holds when |
| --- | --- | --- |
| `member(x, s)` | `−α × +set(α)` | `x` is an element of `s`; one answer per element, in canonical order |
| `int::add(a, b, c)`, `int::sub`, `int::mul` | `+int × +int × −int` | `c` is `a + b`, `a − b`, `a · b` |
| `int::div(a, b, q)`, `int::mod(a, b, r)` | `+int × +int × −int` | `b ≠ 0`; floored: `int::div(-7, 2, q)` gives `-4`, `int::mod(-7, 2, r)` gives `1` |
| `ord::lt(a, b)`, `ord::le`, `ord::eq`, `ord::ne` | `+α × +α` | `<`, `≤`, `=`, `≠` in the canonical order |
| `string::length(s, n)` | `+string × −int` | `n` is the number of characters (Unicode scalar values) |
| `string::concat(s, t, u)` | `+string × +string × −string` | `u` is `s` then `t` |
| `string::slice(s, i, n, t)` | `+string × +int × +int × −string` | `t` is the `n` characters of `s` from position `i` (from 0), all present |
| `string::code(s, i, n)` | `+string × +int × −int` | `n` is the number of the character at position `i` |
| `string::of_code(n, s)` | `+int × −string` | `s` is the one character numbered `n` |
| `string::of_int(n, s)`, `string::to_int(s, n)` | `+int × −string`, `+string × −int` | `s` is a decimal numeral of `n`; `to_int` accepts `-`, leading zeros and `-0` |
| `set::insert(x, s, t)` | `+α × +set(α) × −set(α)` | `t` is `s` with `x` |
| `set::union(s, t, u)`, `set::inter`, `set::diff` | `+set(α) × +set(α) × −set(α)` | `u` is `s ∪ t`, `s ∩ t`, `s ∖ t` |
| `set::card(s, n)` | `+set(α) × −int` | `n` is the number of elements |
| `set::min(s, x)`, `set::max(s, x)` | `+set(α) × −α` | `s` is not empty; least or greatest element |

A call without an answer fails its branch: there is no error value. The `ord::` tests are
the only built-ins allowed in a predicate that `@gpu all` evaluates.

## Restrictions

- Reserved words: `member tup all tabled once if then else wait spawn new exists data ext
  Ext pred table proc rows row main int string ch fut set prom`.
- A spelling is at most one of: constructor, environment channel, pure predicate,
  procedure. Binders cannot reuse those spellings.
- Predicates and procedures have at least one parameter. Constants are written without
  parentheses.
- Base types: `int` (no size limit), `string` (not Unicode-normalized). Set element types
  contain no `ch` or `fut`.
- A set written in a program holds values only: `{1, x}` is rejected; use
  `set::insert(x, {1}, s)`.
- Exactly one initial process. Mailbox capacity at least 1.

## Values in output, input and tests

A value is an integer, a string, a constant, a constructor applied to values, or a set
`{v₁,…,vₙ}`. Output is canonical: no spaces, set elements in canonical order without
duplicates (`pair(42,done)`, `{b,c,d}`). The canonical order is numeric for `int`,
code-point lexicographic for `string`, declaration order of constructors for data types,
then arguments left to right. On input a set may be written in any order and with
duplicates.
