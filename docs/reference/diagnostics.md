# Diagnostics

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

## Every error at once

A program that is refused is told all its errors of one kind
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
