# Files: tables read, sets written

A table of a program may lie in a file, and a run may write its sets to files. Both know the same formats.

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

**Memory.** Such a table is kept by columns (since `1.0.0-beta.23`): each number of 64 bits takes eight bytes, and each string, constant or rational four, beside a list that has every different one of the column once. While
the file is read, its text is in memory, too.

**Printing.** `streamlog fmt` prints such a table as it is declared, with its written rows
and its `from`, `format` and `encoding`, not with the rows of the file, in both syntaxes:
the printed program reads the file again when it is loaded.

## Sets written to files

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
