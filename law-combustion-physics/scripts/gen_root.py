#!/usr/bin/env python3
"""Regenerate LawCP.lean so that it imports every module under LawCP/."""
import pathlib

root = pathlib.Path(__file__).resolve().parent.parent
mods = sorted(
    ".".join(p.relative_to(root).with_suffix("").parts)
    for p in (root / "LawCP").rglob("*.lean")
)
text = "\n".join(f"import {m}" for m in mods) + "\n"
(root / "LawCP.lean").write_text(text)
print(f"LawCP.lean imports {len(mods)} modules")
