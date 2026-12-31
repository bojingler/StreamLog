# In an editor

[`editors/vscode/`](../../editors/vscode/) has the grammars of both syntaxes for syntax highlighting, as an extension that Visual Studio Code loads from
the directory; its [README](../../editors/vscode/README.md) says how. Other editors that read TextMate grammars can use the files in `syntaxes/`.

Checking as you type is not part of it. `streamlog check <file>` tells all errors of one kind at once, with file, line and column
([*Every error at once*](../reference/diagnostics.md#every-error-at-once)).
