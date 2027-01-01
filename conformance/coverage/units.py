"""units.py [<specification>]: the normative sections of the specification, cut into numbered units: one for each sentence, rule and row of a table.

Writes `units.tsv` beside itself: the unit's number, a fingerprint of its text, its kind, its line, its text.
The number is the section and the place in it; the fingerprint changes with the text, so an entry of `table.tsv` that was made for another text is seen.
"""
import os, re, sys

here = os.path.dirname(os.path.abspath(__file__))
spec = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "../../spec/foundation_specification.md")
# 2.6 and 5.1 to 5.3 are cases themselves, 3.8 to 3.10 examples, 4.1 to 4.3 and 4.5 are proved or are cases of the proofs.
NORMATIVE = {*(f"1.{i}" for i in range(1, 10)), "2.1", "2.2", "2.3", "2.4", "2.5", "2.7", *(f"3.{i}" for i in range(1, 8)), "4.4", "5"}
ABBREVIATIONS = ("e.g.", "i.e.", "cf.", "resp.", "etc.", "vs.", "Ex.", "No.")


def fingerprint(text):
    """FNV-1a with 64 bits, as for the corpus: it finds what was changed, and is no protection against intent."""
    h = 0xCBF29CE484222325
    for b in text.encode():
        h = (h ^ b) * 0x100000001B3 % 2**64
    return f"{h:016x}"


def sentences(text):
    """Cut after a full stop, a colon or a semicolon that ends a sentence; code in backticks is never cut."""
    out, start, code, depth = [], 0, False, 0
    for i, c in enumerate(text):
        if c == "`":
            code = not code
        elif not code and c in "([":
            depth += 1
        elif not code and c in ")]":
            depth = max(0, depth - 1)
        elif not code and not depth and c == "." and (i + 1 == len(text) or text[i + 1] in " *"):
            j = i + 1
            while j < len(text) and text[j] in "*":
                j += 1
            rest = text[j:].lstrip()
            if rest and not (rest[0].isupper() or rest[0] in "`*(—§0123456789∀⟨"):
                continue
            if text[start:i + 1].rstrip().endswith(ABBREVIATIONS):
                continue
            if text[start:j].strip():
                out.append(text[start:j].strip())
            start = j
    if text[start:].strip():
        out.append(text[start:].strip())
    # A lone label such as **Ends.** belongs to what follows.
    joined = []
    for s in out:
        if joined and len(re.sub(r"[*\s]", "", joined[-1])) < 30 and re.match(r"^(- )?\*", joined[-1]) and joined[-1].endswith(("*", ".")):
            joined[-1] += " " + s
        else:
            joined.append(s)
    return joined


def units(lines):
    section, fenced, block, first = None, False, [], 0
    found = []

    def close(kind):
        nonlocal block
        text = ("\n" if kind == "rule" else " ").join(block).strip()
        if section and text:
            if kind == "text":
                found.extend((section, "sentence", first, s) for s in sentences(text))
            else:
                found.append((section, kind, first, " ⏎ ".join(l.strip() for l in text.split("\n") if l.strip())))
        block = []

    for number, line in enumerate(lines, 1):
        if line.startswith("```"):
            close("rule" if fenced else "text")
            fenced = not fenced
            continue
        if fenced:
            # Blank lines part the rules of a block.
            if not line.strip():
                close("rule")
                continue
        else:
            heading = re.match(r"^#{2,4} (.*)", line)
            if heading:
                close("text")
                number_of = re.match(r"(\d+(?:\.\d+)?)", heading.group(1))
                section = number_of.group(1) if number_of and number_of.group(1) in NORMATIVE else None
                continue
            if not line.strip():
                close("text")
                continue
            if line.startswith("|"):
                close("text")
                if re.match(r"^\|[\s:|-]+\|$", line):
                    if section:
                        found.pop()  # the line above it is the head of the table
                elif section:
                    found.append((section, "row", number, line.strip()))
                continue
            if re.match(r"^\s*([-*]|\d+\.) ", line):
                close("text")
        if not block:
            first = number
        block.append(line.rstrip() if fenced else line.strip())
    close("text")
    return found


if __name__ == "__main__":
    text = open(spec, encoding="utf-8").read()
    count, rows = {}, []
    for section, kind, line, unit in units(text.split("\n")):
        count[section] = count.get(section, 0) + 1
        unit = unit.replace("\t", " ")
        rows.append(f"{section}:{count[section]:03}\t{fingerprint(unit)}\t{kind}\t{line}\t{unit}")
    with open(os.path.join(here, "units.tsv"), "w", encoding="utf-8") as f:
        f.write("unit\tfingerprint\tkind\tline\ttext\n" + "\n".join(rows) + "\n")
    print(len(rows), "units:", ", ".join(f"§{s} {n}" for s, n in count.items()))
