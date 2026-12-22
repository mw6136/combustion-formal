# Formalizing combustion and turbulence textbooks in Lean

[![Build](https://github.com/mw6136/combustion-formal/actions/workflows/build.yml/badge.svg)](https://github.com/mw6136/combustion-formal/actions/workflows/build.yml)

Lean 4 + Mathlib formalizations of the exact mathematics in three textbooks on combustion and
turbulent flows. Each book is a self-contained Lean project in its own folder, with its own
Lean and Mathlib versions (at present all three pin `v4.15.0`). The formalizations are
independent and contain no text from the books. Equation numbers in the Lean files refer to the
books.

## Books

| Folder | Book | Publisher's page |
| --- | --- | --- |
| [`law-combustion-physics/`](law-combustion-physics/) | C. K. Law, *Combustion Physics* (Cambridge University Press, 2006) | [Cambridge Core](https://www.cambridge.org/core/books/combustion-physics/8259DA7A712262E03DD72C365F89F32E) |
| [`peters-turbulent-combustion/`](peters-turbulent-combustion/) | N. Peters, *Turbulent Combustion* (Cambridge University Press, 2000) | [Cambridge Core](https://www.cambridge.org/core/books/turbulent-combustion/4A93A00CCA922A28D8E5316744D8CF8F) |
| [`pope-turbulent-flows/`](pope-turbulent-flows/) | S. B. Pope, *Turbulent Flows* (Cambridge University Press, 2000) | [Cambridge Higher Education](https://www.cambridge.org/highereducation/books/turbulent-flows/C58EFF59AF9B81AE6CFAC9ED16486B3A) |

Each book has the same documents, organized the same way:

- `README.md`: status, building, layout, conventions, coverage, the corrigendum (the errors
  found in the book, each with the Lean theorem that settles it; Law's also covers the solution
  manual, and Pope's checks the author's published corrections), what is not formalized,
  scripts, possible Mathlib contributions, and the citation;
- `EQUATIONS.md`: the map from the book's equation numbers to the Lean declarations that
  formalize them, with a coverage table; for Law's and Pope's books it is generated from the
  docstrings by `scripts/eq_map.py`, and for Peters' book it is maintained by hand.

## How the build works

On every push and pull request (and when started by hand from the Actions tab),
`.github/workflows/build.yml` finds each top-level folder that contains a `lakefile.toml` or
`lakefile.lean` and builds it in a separate job, so one book's failure doesn't hide another's
result. A newer push to the same branch cancels a run that is still going. Each job:

- fails if a `.lean` file of that folder contains the word `sorry` or `admit` (comments
  included) or a line that starts with `axiom`;
- installs the toolchain pinned in that folder's `lean-toolchain`;
- downloads Mathlib's prebuilt cache;
- runs `lake build`;
- if the build fails and the book has `scripts/all_errors.py`, runs it to list every error and
  uploads its report, `build-errors.txt`, with the log of each attempt (`build-round-*.log`), as
  the artifact `build-errors-<folder>`;
- attaches the resolved `lake-manifest.json` as the artifact `lake-manifest-<folder>`.

## Adding a book

1. Put the book's Lean project in a new top-level folder, named in lowercase with hyphens
   (for example, `author-book-title/`). Its `lakefile.toml` (or `lakefile.lean`) and
   `lean-toolchain` go directly inside that folder.
2. Leave out any `.github` folder that came with the project. GitHub only runs workflows
   stored at the top of the repository, and the shared one picks up the new folder
   automatically.
3. Add the book to the table above and its reference to the citations below.

## Building one book on your own computer

```sh
# install elan: https://github.com/leanprover/elan
cd peters-turbulent-combustion
lake exe cache get   # downloads Mathlib's compiled files (several GB)
lake build
```

## Citing the books

### References

- C. K. Law, *Combustion Physics*, Cambridge University Press, Cambridge, 2006.
  [doi:10.1017/CBO9780511754517](https://doi.org/10.1017/CBO9780511754517)
- N. Peters, *Turbulent Combustion*, Cambridge Monographs on Mechanics, Cambridge University
  Press, Cambridge, 2000.
  [doi:10.1017/CBO9780511612701](https://doi.org/10.1017/CBO9780511612701)
- S. B. Pope, *Turbulent Flows*, Cambridge University Press, Cambridge, 2000.
  [doi:10.1017/CBO9780511840531](https://doi.org/10.1017/CBO9780511840531)

### BibTeX

```bibtex
@book{Law2006,
  author    = {Law, Chung K.},
  title     = {Combustion Physics},
  publisher = {Cambridge University Press},
  address   = {Cambridge},
  year      = {2006},
  doi       = {10.1017/CBO9780511754517},
  url       = {https://www.cambridge.org/core/books/combustion-physics/8259DA7A712262E03DD72C365F89F32E}
}

@book{Peters2000,
  author    = {Peters, Norbert},
  title     = {Turbulent Combustion},
  series    = {Cambridge Monographs on Mechanics},
  publisher = {Cambridge University Press},
  address   = {Cambridge},
  year      = {2000},
  doi       = {10.1017/CBO9780511612701},
  url       = {https://www.cambridge.org/core/books/turbulent-combustion/4A93A00CCA922A28D8E5316744D8CF8F}
}

@book{Pope2000,
  author    = {Pope, Stephen B.},
  title     = {Turbulent Flows},
  publisher = {Cambridge University Press},
  address   = {Cambridge},
  year      = {2000},
  doi       = {10.1017/CBO9780511840531},
  url       = {https://www.cambridge.org/highereducation/books/turbulent-flows/C58EFF59AF9B81AE6CFAC9ED16486B3A}
}
```
