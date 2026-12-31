# StreamLog for Visual Studio Code

Syntax highlighting for StreamLog programs: the formal syntax (`.sl`) and the
KL1-flavoured syntax (`.kl1`), as `docs/language/syntax.md` defines them. It colours declarations
and the names they declare, the heads of clauses, keywords (negation, `not` or `¬`, and the
words of an aggregate before its braces, `count{…}` among them), the built-ins of the reserved
namespaces (`int::add`, `set::card`, …), types and type parameters, numbers and rationals,
strings, comments, operators, and in the KL1-flavoured syntax the variables. `%` comments
a line, and the brackets, `⟨ ⟩` included, are matched.

It is not published in a marketplace. To use it, link or copy this directory into the
editor's extensions and restart the editor:

```
ln -s "$PWD/editors/vscode" ~/.vscode/extensions/streamlog      # from a clone of the repository
```

The grammars in `syntaxes/` are TextMate grammars, which other editors read as well: the
JetBrains IDEs import this directory through their TextMate Bundles settings.

`crates/streamlog/tests/editors.rs` keeps them in step with the language: every keyword
and reserved namespace has a pattern, and the version follows the workspace.
