"""The facts of StreamLog programs in the KL1 syntax, for analysis-server.kl1: which predicates,
procedures, tables, types, constructors and channels each file defines, where it uses them, and what it includes.
It stands in for an editor, which would send the facts of a file whenever it has changed.

    python3 facts.py [--lib <dir>] <file>... [-- <question>...]

prints the lines of the server's protocol for each file and then the questions (`problems`
unless given). `include(name)` is a file of the library, in <dir> (default: lib). It reads
programs with patterns and not with a parser: enough for programs that pass `streamlog check`.
"""

import os
import re
import sys

NAME = r"[a-z][A-Za-z0-9_]*(?:::[a-z][A-Za-z0-9_]*)*"
# What the language itself brings: types, the prelude, the built-ins, and words of the syntax.
OWN = set("ch snd rcv fut prom list set rat int string pair nil cons true false".split())
OWN |= set("member wait all once if then else not on new spawn group tabled gpu exists".split())
OWN |= set("from div mod count sum min max main".split())
SPACES = {"int", "rat", "string", "set", "ord", "std"}


def blank(text):
    """The text with comments and strings blanked out, line by line as long as it was."""
    return re.sub(r'"(?:\\.|[^"\\\n])*"|%[^\n]*', lambda m: " " * len(m[0]), text)


def facts(path, lib):
    text = open(path, encoding="utf-8").read()
    code = blank(text)
    line = lambda at: code.count("\n", 0, at) + 1
    for m in re.finditer(r':-\s*include\(\s*(?:"([^"]+)"|(\w+))\s*\)', text):
        if code[m.start()] == ":":
            here = os.path.join(os.path.dirname(path), m[1]) if m[1] else os.path.join(lib, m[2] + ".kl1")
            yield "import " + os.path.normpath(here)
    # A clause or a declaration ends with a period before white space.
    at = 0
    for end in re.finditer(r"\.(?=\s|$)", code):
        begin = at + len(code[at:]) - len(code[at:].lstrip())
        clause, at = code[begin : end.start()], end.end()
        declared = re.match(r":-\s*(pred|proc|table|data|ext|include)\b", clause)
        if declared and declared[1] == "include":
            continue
        # Variables begin with a capital or `_` and type parameters with `''`, so every other
        # name defines or uses. The head of a clause does neither. After `data` the type and its
        # constructors are defined, the names after `=` and after each `|` outside parentheses.
        depth, first = 0, True
        tokens = re.compile(rf"(?<![\w:']){NAME}(?!\w)|[=|()]")
        for m in tokens.finditer(clause, declared.end() if declared else 0):
            if m[0] in "=|()":
                depth += {"(": 1, ")": -1}.get(m[0], 0)
                first = first or (m[0] in "=|" and depth == 0 and declared and declared[1] == "data")
                continue
            channel = declared and declared[1] == "ext" and re.match(r"\s*:(?!:)", clause[m.end() :])
            where = f"{line(begin + m.start())} {m[0]}"
            if declared and (first or channel):
                yield "define " + where
            elif not first and m[0].split("::")[0] not in SPACES:
                yield "use " + where
            first = False


def main(args):
    lib = "lib"
    questions = ["problems"]
    if "--" in args:
        questions = args[args.index("--") + 1 :]
        args = args[: args.index("--")]
    if args[:1] == ["--lib"]:
        lib, args = args[1], args[2:]
    for path in args:
        print("begin", os.path.normpath(path))
        found = list(facts(path, lib))
        # A word of the language is a use only in a file that gives it a meaning of its own.
        defined = {fact.split()[2] for fact in found if fact.startswith("define")}
        for fact in found:
            if not fact.startswith("use") or fact.split()[2] not in OWN - defined:
                print(fact)
        print("end")
    for question in questions:
        print(question)


if __name__ == "__main__":
    main(sys.argv[1:])
