#!/usr/bin/env python3
"""Build EQUATIONS.md: which Lean declarations formalize which numbered equations of the book.

Every declaration whose docstring cites an equation number, written `(x.y)`, `Eq. (x.y)` or as a
range `Eqs. (x.y)–(x.z)`, is listed under each number it cites; a range counts for every number
in it, and a lettered sub-equation such as `(x.ya)` counts for its number `(x.y)`. The book's
equation numbers, one per line, are read from scripts/equation_numbers.txt for the coverage
table. Equations accounted for without a formalization are read, with the reason, from
scripts/accounted.tsv when that file exists, and are reported separately.

The books of this repository share this script; only the settings at the top differ.

Run from the book folder (the folder with lakefile.toml):  python3 scripts/eq_map.py
"""

import os
import re
from collections import defaultdict

# ---- Settings for this book ------------------------------------------------------------------

ROOT = "LawCP"
# One equation number, without the parentheses: (chapter.section.equation) in the book;
# (chapter.S.problem.equation) or (chapter.S.equation) in the solution manual.
NUMBER = r"\d+\.S\.\d+(?:\.\d+)?|\d+\.\d+\.\d+"
# A range that spans more equations than this is not expanded: only its end points count.
MAX_RANGE = 40
INTRO = [
    "Equation numbers refer to C. K. Law, *Combustion Physics* (Cambridge University Press, 2006).",
    "Book equations are numbered (chapter.section.equation); equations of the solution manual are",
    "numbered (chapter.S.problem.equation), or (chapter.S.equation) in the manual's Chapters 1–3,",
    "5, 7, 8 (except Problem 8.6), and 12, and are listed after the book equations of their",
    "chapter. A lettered sub-equation, such as (5.6.9a), is listed under its number. Where an",
    "equation is exact, a declaration that cites it proves it; where it is a definition, a",
    "postulated model, an approximation, or a numerical fit, the declarations prove what can be",
    "stated exactly about it (see \"What is not formalized\" in the README).",
]
CHAPTER_NAMES = {
    "1": "Chemical thermodynamics",
    "2": "Chemical kinetics",
    "3": "Oxidation mechanisms of fuels",
    "4": "Transport phenomena",
    "5": "Conservation equations",
    "6": "Laminar nonpremixed flames",
    "7": "Laminar premixed flames",
    "8": "Limit phenomena",
    "9": "Asymptotic structure of flames",
    "10": "Aerodynamics of laminar flames",
    "11": "Combustion in turbulent flows",
    "12": "Combustion in boundary-layer flows",
    "13": "Combustion in two-phase flows",
    "14": "Combustion in supersonic flows",
}

# ---- End of settings -------------------------------------------------------------------------

NUMBERS = os.path.join("scripts", "equation_numbers.txt")
ACCOUNTED = os.path.join("scripts", "accounted.tsv")
OUT = "EQUATIONS.md"

# A letter after the number marks a sub-equation, which counts for its number.
SINGLE_RE = re.compile(r"\((" + NUMBER + r")[a-z]?\)")
RANGE_RE = re.compile(r"\((" + NUMBER + r")[a-z]?\)\s*[–-]\s*\((" + NUMBER + r")[a-z]?\)")
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|instance|inductive)\s+([^\s:({\[]+)")
NS_RE = re.compile(r"^\s*namespace\s+(\S+)")
END_RE = re.compile(r"^\s*end\s+(\S+)")


def chapter_key(ch: str):
    return (0, int(ch), "") if ch.isdigit() else (1, 0, ch)


def eq_key(eq: str):
    parts = eq.split(".")
    rest = parts[1:]
    return chapter_key(parts[0]) + ("S" in rest, [int(p) for p in rest if p != "S"])


def chapter_label(ch: str) -> str:
    return f"Chapter {ch}" if ch.isdigit() else f"Appendix {ch}"


def expand(a: str, b: str):
    pa, pb = a.split("."), b.split(".")
    if pa[:-1] != pb[:-1]:
        return [a, b]
    lo, hi = int(pa[-1]), int(pb[-1])
    if not 0 <= hi - lo <= MAX_RANGE:
        return [a, b]
    return [".".join(pa[:-1] + [str(n)]) for n in range(lo, hi + 1)]


def cited_equations(doc: str):
    found = set()
    for m in RANGE_RE.finditer(doc):
        found.update(expand(m.group(1), m.group(2)))
    found.update(m.group(1) for m in SINGLE_RE.finditer(doc))
    return found


def mask_comments(text: str) -> str:
    """Blank out line comments and block comments other than docstrings (`/-- ... -/`),
    keeping newlines, so that prose in comments is never read as code."""
    out = list(text)
    i, n = 0, len(text)
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = " "
            i = j
        elif text.startswith("/-", i):
            doc = text.startswith("/--", i) and not text.startswith("/--/", i)
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            if not doc:
                for k in range(i, j):
                    if out[k] != "\n":
                        out[k] = " "
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = j + 1
        else:
            i += 1
    return "".join(out)


def scan_file(path: str):
    """Yield (full declaration name, cited equations) for every documented declaration."""
    lines = mask_comments(open(path, encoding="utf-8").read()).split("\n")
    namespaces = []
    pending_doc = None
    i = 0
    while i < len(lines):
        line = lines[i]
        stripped = line.strip()
        if stripped.startswith("/--"):
            doc = [line]
            while "-/" not in lines[i] and i + 1 < len(lines):
                i += 1
                doc.append(lines[i])
            pending_doc = "\n".join(doc)
            rest = lines[i].split("-/", 1)[1]
            if not rest.strip():
                i += 1
                continue
            line, stripped = rest, rest.strip()
        ns = NS_RE.match(line)
        if ns:
            namespaces.append(ns.group(1))
        end = END_RE.match(line)
        if end and namespaces and namespaces[-1] == end.group(1):
            namespaces.pop()
        decl = DECL_RE.match(line)
        if decl and pending_doc is not None:
            yield ".".join(namespaces + [decl.group(2)]), cited_equations(pending_doc)
            pending_doc = None
        elif stripped and not stripped.startswith(("@[", "--")) and decl is None:
            pending_doc = None
        i += 1


def lean_files(root: str):
    for dirpath, dirnames, files in os.walk(root):
        # skip hidden folders such as .lake, and temporary folders whose names start with ~
        dirnames[:] = sorted(d for d in dirnames if not d.startswith((".", "~")))
        for name in sorted(files):
            if name.endswith(".lean"):
                yield os.path.join(dirpath, name)


def read_list(path: str):
    with open(path, encoding="utf-8") as f:
        return [ln.strip() for ln in f if ln.strip() and not ln.startswith("#")]


def read_accounted():
    """Equations accounted for without a formalization: {equation: reason}."""
    accounted = {}
    if os.path.exists(ACCOUNTED):
        with open(ACCOUNTED, encoding="utf-8") as f:
            for line in f:
                line = line.rstrip("\n")
                if not line.strip() or line.startswith("#"):
                    continue
                eq, _, reason = line.partition("\t")
                accounted[eq.strip()] = reason.strip()
    return accounted


def main() -> None:
    accounted = read_accounted()
    has_accounted = os.path.exists(ACCOUNTED)
    numbers = sorted(set(read_list(NUMBERS)), key=eq_key)
    in_book = set(numbers)
    by_eq = defaultdict(set)
    n_decls = 0
    for path in lean_files(ROOT):
        rel = path.replace(os.sep, "/")
        for decl, eqs in scan_file(path):
            n_decls += 1
            for eq in eqs:
                by_eq[eq].add((decl, rel))
    chapters = sorted({eq.split(".")[0] for eq in numbers}, key=chapter_key)

    def chapter_eqs(ch):
        return [e for e in numbers if e.split(".")[0] == ch]

    out = ["# Equation map", ""] + INTRO + [
        "",
        "Generated by `scripts/eq_map.py` from the docstrings of the Lean declarations; do not",
        "edit by hand. An equation counts as cited when the docstring of at least one",
        "declaration cites it, directly or inside a cited range. Each entry lists those",
        "declarations and their files.",
    ]
    if has_accounted:
        out += [
            "Equations accounted for without a formalization are listed, with the reason, in",
            "`scripts/accounted.tsv` and in the chapter sections below.",
        ]
    out += ["", f"Documented declarations: {n_decls}.", "", "## Coverage", ""]
    if has_accounted:
        out += ["| Chapter | Title | Equations | Cited | Accounted for | Not cited |",
                "| --- | --- | ---: | ---: | ---: | ---: |"]
    else:
        out += ["| Chapter | Title | Equations | Cited | Not cited |",
                "| --- | --- | ---: | ---: | ---: |"]
    total = cited_total = acc_total = 0
    for ch in chapters:
        eqs = chapter_eqs(ch)
        cited = [e for e in eqs if e in by_eq]
        acc = [e for e in eqs if e not in by_eq and e in accounted]
        total += len(eqs)
        cited_total += len(cited)
        acc_total += len(acc)
        rest = len(eqs) - len(cited) - len(acc)
        row = f"| {chapter_label(ch)} | {CHAPTER_NAMES.get(ch, '')} | {len(eqs)} | {len(cited)} | "
        out.append(row + (f"{len(acc)} | {rest} |" if has_accounted else f"{rest} |"))
    rest_total = total - cited_total - acc_total
    out.append(f"| **All** | | **{total}** | **{cited_total}** | "
               + (f"**{acc_total}** | **{rest_total}** |" if has_accounted else f"**{rest_total}** |"))
    out.append("")
    for ch in chapters:
        out += [f"## {chapter_label(ch)}: {CHAPTER_NAMES.get(ch, '')}", ""]
        eqs = chapter_eqs(ch)
        # book equations of the chapter, then its solution-manual equations (if any)
        cited_here = sorted((e for e in by_eq if e.split(".")[0] == ch
                             and (e in in_book or "S" in e.split("."))), key=eq_key)
        if cited_here:
            out += ["| Equation | Declarations |", "| --- | --- |"]
            for e in cited_here:
                cell = "<br>".join(f"`{d}` ({f})" for d, f in sorted(by_eq[e]))
                out.append(f"| ({e}) | {cell} |")
            out.append("")
        acc = [e for e in eqs if e not in by_eq and e in accounted]
        if acc:
            out += ["### Accounted for, not formalized", "", "| Equation | Reason |", "| --- | --- |"]
            for e in acc:
                out.append(f"| ({e}) | {accounted[e].replace('|', chr(92) + '|')} |")
            out.append("")
        missing = [e for e in eqs if e not in by_eq and e not in accounted]
        if missing:
            out += ["Not cited: " + ", ".join(f"({e})" for e in missing), ""]
    # Solution-manual numbers (with an "S") are not in the book's list by design.
    extra = sorted((e for e in by_eq if e not in in_book and "S" not in e.split(".")),
                   key=eq_key)
    if extra:
        out += ["## Citations of numbers not in `scripts/equation_numbers.txt`", "",
                ", ".join(f"({e})" for e in extra), ""]
    for e in sorted((e for e in accounted if e in by_eq), key=eq_key):
        print(f"warning: ({e}) is in {ACCOUNTED} but is also cited by a declaration")
    for e in sorted((e for e in accounted if e not in in_book), key=eq_key):
        print(f"warning: ({e}) in {ACCOUNTED} is not in {NUMBERS}")
    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(out))
    print(f"Wrote {OUT}: {cited_total}/{total} equations cited by {n_decls} documented "
          f"declarations; {acc_total} accounted for; {rest_total} not cited.")


if __name__ == "__main__":
    main()
