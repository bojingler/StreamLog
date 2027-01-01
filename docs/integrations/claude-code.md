# Claude Code and StreamLog

The repository carries [Claude Code](https://code.claude.com) skills for people who write
StreamLog programs, in `.claude/skills/`:

| Skill | What it teaches |
| --- | --- |
| `streamlog-programming` | The language in both syntaxes, with its operators, tested idioms, and why the checker rejects a program |
| `streamlog-run-and-test` | The command line, exit statuses and diagnostics, debugging, and tests with `% events:` through `streamlog test` |
| `streamlog-bulk-queries` | `all`, `tabled all` and `@gpu all`, GPU eligibility, devices and batching |
| `streamlog-embedding` | Running programs from a Rust host, or from any program over pipes |

The plugin also declares the workspace server, `streamlog mcp` (*docs/language/syntax.md*, *The
workspace server*), with the project as its directory: its tools appear in Claude Code as
`mcp__plugin_streamlog_streamlog__check` and so on, and `/mcp` lists it. It needs
`streamlog` on the `PATH` (`cargo install streamlog --version 1.0.0-beta.25`); without it, `/mcp`
shows the server as failed and the skills go on working through the command line. Its writes
(`define`, `remove`) bypass Claude Code's own edit permissions and change tracking, so keep
the project under version control. Watch what it does with `tail -f
.streamlog/transcript.log`.

They were evaluated for 0.2.0, 0.3.0, 0.4.0 and Beta: assistants that have only the skills and the binary write the
programs the release names. For 0.2.0 they wrote all fourteen classics, each with the right
answer and without a rejection for types, modes or linearity, and what they had to guess
went into the skills ([`docs/verification/evaluations/0.2.md`](../verification/evaluations/0.2.md)). For 0.3.0 they
wrote all seven programs of knowledge at scale, from files, each right at its first attempt
and without a diagnostic; the grammar of aggregates and what one gives for an empty group,
which they had to guess, are in the skills now
([`docs/verification/evaluations/0.3.md`](../verification/evaluations/0.3.md)). For 0.4.0 they wrote nine programs of
streams, failures, time and JSON, all right; one of them showed that a run lost input lines
while a timer was pending, which is fixed
([`docs/verification/evaluations/0.4.md`](../verification/evaluations/0.4.md)). For Beta they repaired a program of an alpha
version, found and cured a deadlock, and wrote a search tree, a query on a GPU and a server on TCP, all right; the
skills now also say what a passing test does not show
([`docs/verification/evaluations/1.0-beta.md`](../verification/evaluations/1.0-beta.md)).

Claude Code finds them by itself in a clone of this repository. To use them in a project of
your own, add the repository as a plugin marketplace and install the plugin `streamlog`:

```
claude plugin marketplace add bojingler/StreamLog   # from GitHub; or ./StreamLog, a local clone
claude plugin install streamlog@streamlog
```

The skills are held to the implementation as far as a test can do it (`cargo test -p streamlog --test skills --test documents`): every program in them passes the checker and
shows its stated trace on both machines, or is refused with the message it names; what [choosing-a-form.md](../performance/choosing-a-form.md) says of the engine is compared with the engine; options, devices and built-ins are those of the program; and the
host program of the embedding skill is built and linted with the workspace. The sentences around them no test reads. They were last gone through one by one, against the program, for `1.0.0-beta.20`.
