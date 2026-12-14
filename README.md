# Formalizing combustion textbooks in Lean

[![Build](https://github.com/mw6136/combustion-formal/actions/workflows/build.yml/badge.svg)](https://github.com/mw6136/combustion-formal/actions/workflows/build.yml)

Lean 4 + Mathlib formalizations of the exact mathematics in combustion textbooks. Each book is
a self-contained Lean project in its own folder, with its own Lean and Mathlib versions. The
formalizations are independent and contain no text from the books. Equation numbers in the
Lean files refer to the books.

| Folder | Book |
| --- | --- |
| [`peters-turbulent-combustion/`](peters-turbulent-combustion/) | N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000) |
| [`law-combustion-physics/`](peters-turbulent-combustion/) | C. K. Law, *Combustion Physics* (Cambridge University Press, 2006) |
| [`pope-turbulent-flows/`](peters-turbulent-combustion/) | S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000) |

Each book's own README lists what is formalized, what is not and why, and the errata found.

## How the build works

On every push, `.github/workflows/build.yml` finds each top-level folder that contains a
`lakefile.toml` or `lakefile.lean` and builds it in a separate job, so one book's failure
doesn't hide another's result. Each job:

- installs the toolchain pinned in that folder's `lean-toolchain`;
- downloads Mathlib's prebuilt cache;
- runs `lake build`;
- fails if `sorry`, `admit`, or `axiom` appears in that folder's Lean files.

## Adding a book

1. Put the book's Lean project in a new top-level folder, named in lowercase with hyphens
   (for example, `author-book-title/`). Its `lakefile.toml` (or `lakefile.lean`) and
   `lean-toolchain` go directly inside that folder.
2. Leave out any `.github` folder that came with the project. GitHub only runs workflows
   stored at the top of the repository, and the shared one picks up the new folder
   automatically.
3. Add the book to the table above.

## Building one book on your own computer

```sh
# install elan: https://github.com/leanprover/elan
cd peters-turbulent-combustion
lake exe cache get   # downloads Mathlib's compiled files (several GB)
lake build
```
