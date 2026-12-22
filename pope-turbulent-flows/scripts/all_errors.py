#!/usr/bin/env python3
"""List every Lean error in this book in one CI run.

`lake build` never compiles a file whose imports failed, so an error near the bottom of the
import graph hides the errors of every file above it until the next run. When the build fails,
the CI runs this script from the book folder (the folder with `lakefile.toml`). It repeats
`lake build`, and after each attempt it rewrites the declarations that had errors, in the
runner's checkout only:

* a declaration whose proof (or body) has an error gets `:= sorry` in place of the proof;
* a declaration whose statement has an error, or that still has an error after its proof was
  replaced, is blanked out.

Every rewrite keeps the line count, so the line numbers in the report are those of the
committed files. The script stops when the build succeeds or when an attempt makes no further
progress, then prints the report and writes it to `build-errors.txt`. It never commits or
pushes anything, and it exits with status 1 whenever it has found an error.

Usage (from the book folder):  python3 scripts/all_errors.py [--max-rounds N]
"""

import os
import re
import subprocess
import sys
import time

MAX_ROUNDS = 40
MSG_MAX_LINES = 80
REPORT = "build-errors.txt"

ANSI_RE = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]")
POSITIONED_RE = re.compile(r"^(error|warning|info): (.+?\.lean):(\d+):(\d+): ?(.*)$")
UNPOSITIONED_RE = re.compile(r"^(error|warning|info): ?(.*)$")
# Lines that end the text of the current message in Lake's output.
BOUNDARY_RE = re.compile(
    r"^(error|warning|info|trace):|^[✖⚠✔ℹ] \[|^Some required builds"
    r"|^Build completed|^Error: Process completed")
GENERIC_ERRORS = ("Lean exited with code", "build failed")

DECL_KEYWORDS = ("theorem", "lemma", "def", "abbrev", "instance", "example", "structure",
                 "inductive", "class", "opaque", "axiom", "irreducible_def")
MODIFIERS = ("private", "protected", "noncomputable", "nonrec", "partial", "unsafe", "scoped",
             "local")
DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:" + "|".join(MODIFIERS) + r")\s+)*("
    + "|".join(DECL_KEYWORDS) + r")\b\s*([^\s:({\[⦃]*)")
OPEN_BRACKETS = "([{⟨⦃"
CLOSE_BRACKETS = ")]}⟩⦄"
# Errors that come from checking the proof term even when Lean reports them at the name.
PROOF_ERROR_HINTS = ("(kernel)", "timeout", "heartbeats", "maximum recursion")


# --------------------------------------------------------------------------------------------
# Reading Lake's output
# --------------------------------------------------------------------------------------------

def normalize_path(path):
    path = os.path.normpath(path)
    if os.path.isabs(path):
        path = os.path.relpath(path)
    return path


def parse_messages(output):
    """Split Lake's output into messages: dicts with sev, file, line, col, text (list)."""
    messages = []
    current = None
    for raw in output.splitlines():
        line = ANSI_RE.sub("", raw).rstrip("\r")
        m = POSITIONED_RE.match(line)
        if m:
            current = {"sev": m.group(1), "file": normalize_path(m.group(2)),
                       "line": int(m.group(3)), "col": int(m.group(4)), "text": [m.group(5)]}
            messages.append(current)
            continue
        if BOUNDARY_RE.match(line):
            current = None
            m = UNPOSITIONED_RE.match(line)
            if m and m.group(1) == "error" and not any(g in m.group(2) for g in GENERIC_ERRORS):
                current = {"sev": "error", "file": None, "line": 0, "col": 0,
                           "text": [m.group(2)]}
                messages.append(current)
            continue
        if current is not None:
            current["text"].append(line)
    for msg in messages:
        while msg["text"] and not msg["text"][-1].strip():
            msg["text"].pop()
    return messages


# --------------------------------------------------------------------------------------------
# Reading Lean sources
# --------------------------------------------------------------------------------------------

def line_offsets(text):
    offsets = [0]
    for i, c in enumerate(text):
        if c == "\n":
            offsets.append(i + 1)
    return offsets


def lines_starting_in_comment(text):
    """For each line, whether it starts inside a block comment or a string literal."""
    states = [False]
    i, n, depth, in_string = 0, len(text), 0, False
    while i < n:
        c = text[i]
        if c == "\n":
            states.append(depth > 0 or in_string)
            i += 1
        elif in_string:
            if c == "\\":
                i += 2
                continue
            if c == '"':
                in_string = False
            i += 1
        elif depth > 0:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/-", i):
            depth = 1
            i += 2
        elif c == '"':
            in_string = True
            i += 1
        else:
            i += 1
    return states


def find_proof_start(text, start, end):
    """Where the proof or body begins: the offset of the first `:=` at bracket depth 0, of a
    `where` clause, or of the line break before the first `| pattern =>` alternative. Text
    from that offset to the end of the declaration can be replaced by `:= sorry`. Returns
    None when there is none of these."""
    i, depth, comment = start, 0, 0
    at_line_start = False
    while i < end:
        c = text[i]
        if comment:
            if text.startswith("/-", i):
                comment += 1
                i += 2
            elif text.startswith("-/", i):
                comment -= 1
                i += 2
            else:
                i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = end if j < 0 else j
            continue
        if text.startswith("/-", i):
            comment = 1
            i += 2
            continue
        if c == '"':
            j = i + 1
            while j < end and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = j + 1
            continue
        if c == "\n":
            at_line_start = True
            i += 1
            continue
        if at_line_start and not c.isspace():
            at_line_start = False
            line_end = text.find("\n", i)
            rest = text[i:end if line_end < 0 else min(line_end, end)]
            if depth == 0 and rest.startswith("| ") and "=>" in rest:
                return text.rfind("\n", start, i)
        if c in OPEN_BRACKETS:
            depth += 1
        elif c in CLOSE_BRACKETS:
            depth = max(depth - 1, 0)
        elif depth == 0 and text.startswith(":=", i):
            return i
        elif (depth == 0 and text.startswith("where", i)
              and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_.'"))
              and (i + 5 >= len(text) or not (text[i + 5].isalnum() or text[i + 5] in "_'"))):
            return i
        i += 1
    return None


def command_groups(text):
    """Split a file into top-level commands. A docstring or an attribute line on its own is
    grouped with the command that follows it. Returns a list of dicts with the first line,
    the end line (exclusive), the declaration keyword and name (if any), and character
    offsets."""
    lines = text.split("\n")
    in_comment = lines_starting_in_comment(text)
    offsets = line_offsets(text)
    starts = []
    for k, line in enumerate(lines):
        if in_comment[k] or not line or line[0].isspace():
            continue
        if line.startswith("--") or line.startswith("-/"):
            continue
        if line.startswith("/-") and not line.startswith("/--") and not line.startswith("/-!"):
            continue
        if line.startswith("/-!"):
            kind = "moddoc"
        elif line.startswith("/--"):
            kind = "doc"
        elif ((line.startswith("@[") and not DECL_RE.match(line))
              or (line.startswith("set_option ") and line.rstrip().endswith(" in"))):
            kind = "attr"
        else:
            kind = "cmd"
        starts.append((k, kind))
    groups = []
    pending = None
    for k, kind in starts:
        if kind in ("doc", "attr"):
            if pending is None:
                pending = k
            continue
        first = k if pending is None else pending
        pending = None
        groups.append({"first": first, "key_line": k})
    if pending is not None:
        groups.append({"first": pending, "key_line": pending})
    for idx, g in enumerate(groups):
        g["end"] = groups[idx + 1]["first"] if idx + 1 < len(groups) else len(lines)
        g["start_off"] = offsets[g["first"]]
        g["end_off"] = offsets[g["end"]] if g["end"] < len(offsets) else len(text)
        m = DECL_RE.match(lines[g["key_line"]])
        g["keyword"] = m.group(1) if m else None
        g["name"] = (m.group(2) or m.group(1)) if m else lines[g["key_line"]].split(" ")[0]
        g["proof_off"] = None
        if m and g["keyword"] not in ("structure", "inductive", "class", "axiom", "opaque"):
            key_off = offsets[g["key_line"]] + m.start(1)
            g["proof_off"] = find_proof_start(text, key_off, g["end_off"])
    return groups


def position_offset(offsets, line, col):
    if line - 1 >= len(offsets):
        return offsets[-1]
    return offsets[line - 1] + col


def group_for(groups, line, col, message):
    """The command that an error at 1-based (line, col) belongs to. A parse error reported at
    the first token of a command usually comes from the command before it."""
    k = line - 1
    for idx, g in enumerate(groups):
        if g["first"] <= k < g["end"]:
            if (idx > 0 and k == g["first"] and col == 0 and message.startswith("unexpected")):
                return groups[idx - 1]
            return g
    return groups[-1] if groups and k >= groups[-1]["end"] else None


# --------------------------------------------------------------------------------------------
# Rewriting
# --------------------------------------------------------------------------------------------

def replace_keep_lines(text, start, end, replacement):
    removed = text[start:end]
    padding = removed.count("\n") - replacement.count("\n")
    if padding < 0:
        raise ValueError("replacement has more lines than the text it replaces")
    return text[:start] + replacement + "\n" * padding + text[end:]


def run_lake_build():
    started = time.time()
    proc = subprocess.run(["lake", "build"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, errors="replace")
    return proc.returncode, proc.stdout, time.time() - started


def main():
    max_rounds = MAX_ROUNDS
    if "--max-rounds" in sys.argv:
        max_rounds = int(sys.argv[sys.argv.index("--max-rounds") + 1])

    errors = {}          # (file, line, col, first line) -> message
    order = []           # keys in the order found
    status = {}          # (file, first line of command) -> "sorry" or "removed"
    names = {}           # same key -> (keyword, name, key line)
    unplaced = []        # errors that could not be tied to a declaration in the last round
    final_unpositioned = []
    succeeded = False
    rounds = 0

    for rounds in range(1, max_rounds + 1):
        code, output, seconds = run_lake_build()
        with open(f"build-round-{rounds}.log", "w", encoding="utf-8") as f:
            f.write(output)
        messages = [m for m in parse_messages(output) if m["sev"] == "error"]
        positioned = [m for m in messages if m["file"] is not None]
        final_unpositioned = [m for m in messages if m["file"] is None]
        new = 0
        for m in positioned:
            key = (m["file"], m["line"], m["col"], m["text"][0] if m["text"] else "")
            if key not in errors:
                errors[key] = m
                order.append(key)
                new += 1
        print(f"Attempt {rounds}: lake build exited with {code} after {seconds:.0f} s; "
              f"{len(positioned)} errors, {new} not seen before.", flush=True)
        if code == 0:
            succeeded = True
            break

        changed = 0
        unplaced = []
        by_file = {}
        for m in positioned:
            by_file.setdefault(m["file"], []).append(m)
        for path, file_messages in sorted(by_file.items()):
            if not os.path.isfile(path) or path.startswith(".lake"):
                unplaced.extend(file_messages)
                continue
            with open(path, encoding="utf-8") as f:
                text = f.read()
            n_lines = text.count("\n")
            groups = command_groups(text)
            offsets = line_offsets(text)
            actions = {}
            for m in file_messages:
                g = group_for(groups, m["line"], m["col"], m["text"][0] if m["text"] else "")
                if g is None or g["keyword"] is None:
                    unplaced.append(m)
                    continue
                key = (path, g["first"])
                names[key] = (g["keyword"], g["name"], g["key_line"] + 1)
                current = status.get(key)
                if current == "removed":
                    continue
                pos = position_offset(offsets, m["line"], m["col"])
                message = "\n".join(m["text"])
                in_proof = g["proof_off"] is not None and (
                    pos >= g["proof_off"] or any(h in message for h in PROOF_ERROR_HINTS))
                if current is None and in_proof:
                    actions.setdefault(key, "sorry")
                else:
                    actions[key] = "removed"
            # Apply from the bottom of the file up, so earlier offsets stay valid.
            for g in sorted(groups, key=lambda g: g["start_off"], reverse=True):
                key = (path, g["first"])
                action = actions.get(key)
                if action is None:
                    continue
                if action == "sorry":
                    start = g["proof_off"]
                    replacement = ":= sorry" if text.startswith(":=", start) else " := sorry"
                    if text[start] == "\n" or text.startswith("where", start):
                        replacement = " := sorry" if text[start] == "\n" else ":= sorry"
                    if g["end_off"] > start and text[g["end_off"] - 1] == "\n":
                        replacement += "\n"
                    text = replace_keep_lines(text, start, g["end_off"], replacement)
                else:
                    text = replace_keep_lines(text, g["start_off"], g["end_off"], "")
                status[key] = action
                changed += 1
            if text.count("\n") != n_lines:
                raise RuntimeError(f"rewriting {path} changed its line count")
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
        print(f"  rewrote {changed} declarations; {len(unplaced)} errors outside any "
              f"declaration.", flush=True)
        if changed == 0:
            break

    # ----------------------------------------------------------------------------------------
    # Report
    # ----------------------------------------------------------------------------------------
    removed_names = {names[k][1].split(".")[-1] for k, v in status.items()
                     if v == "removed" and k in names}
    out = []
    files = sorted({k[0] for k in order})
    out.append(f"{len(order)} errors in {len(files)} files, found in {rounds} build attempts.")
    if succeeded:
        out.append("After the rewrites listed at the end, every file compiled, so no file "
                   "was left unchecked.")
    else:
        out.append("The build still failed after the last attempt; files that import a file "
                   "listed under 'Errors outside any declaration' were not checked.")
    out.append("Line numbers are those of the committed files.")
    out.append("")
    for path in files:
        keys = sorted((k for k in order if k[0] == path), key=lambda k: (k[1], k[2]))
        out.append("=" * 100)
        out.append(f"{path}: {len(keys)} errors")
        out.append("=" * 100)
        for key in keys:
            m = errors[key]
            text = m["text"]
            note = ""
            first = text[0] if text else ""
            if first.startswith(("unknown identifier", "unknown constant")):
                for name in removed_names:
                    if re.search(r"(^|[.'` ])" + re.escape(name) + r"['`]", first):
                        note = "  [probably caused by blanking out a declaration it uses]"
            out.append(f"{path}:{m['line']}:{m['col']}: error: {first}{note}")
            body = text[1:]
            if len(body) > MSG_MAX_LINES:
                body = body[:MSG_MAX_LINES] + [f"... ({len(text) - 1 - MSG_MAX_LINES} more "
                                                f"lines)"]
            out.extend("    " + line for line in body)
            out.append("")
    if unplaced or final_unpositioned:
        out.append("=" * 100)
        out.append("Errors outside any declaration (last attempt)")
        out.append("=" * 100)
        for m in unplaced:
            out.append(f"{m['file']}:{m['line']}:{m['col']}: error: " + "\n    ".join(m["text"]))
        for m in final_unpositioned:
            out.append("error: " + "\n    ".join(m["text"]))
        out.append("")
    if status:
        out.append("=" * 100)
        out.append("Rewrites made on the CI runner to get past the errors (not committed)")
        out.append("=" * 100)
        for key in sorted(status):
            keyword, name, key_line = names.get(key, ("?", "?", key[1] + 1))
            what = "proof replaced by sorry" if status[key] == "sorry" else "blanked out"
            out.append(f"{key[0]}:{key_line}: {keyword} {name}: {what}")
    report = "\n".join(out) + "\n"
    with open(REPORT, "w", encoding="utf-8") as f:
        f.write(report)
    print()
    print(report)
    return 1 if (order or not succeeded) else 0


if __name__ == "__main__":
    sys.exit(main())
