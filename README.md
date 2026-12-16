# Eremenko–Malmquist conjecture

**R40 review manuscript — 16 December 2026.**

This repository investigates the conjecture in Alexandre Eremenko's [October 2026 note](https://www.math.purdue.edu/~eremenko/dvi/malm1.pdf). It now contains a candidate classical proof using Fuchsian descent, minimal conjugate degree, finite-jet separation of pairwise independent conjugates, cyclic trace cancellation and algebroid growth estimates. R39 eliminates the previous dependence on differential model theory. R40 gives an alternative algebraic separation argument via a finite-rank bound for additive relations.

**Not an independently verified solution.** The exact target is defined in Lean but not proved there. The proof was developed with AI assistance; final attribution and disclosure require review.

## Current files

- [Consolidated classical manuscript (R40)](paper/preprint.tex)
- [R39 finite-jet trace separation](paper/R39-jet-trace-separation.md)
- [R40 algebraic finite-rank alternative](paper/R40-algebraic-trace-rank.md)
- [R28 algebraic base descent](paper/R28-base-descent.md)
- [R29 integral-basis argument](paper/R29-one-pole.md)
- [R31 characteristic normalization](paper/R31-normalization-and-low-degree.md)
- [Lean core](MalmquistCore.lean)
- [ProjectVD bridge and target proposition](vd-bridge/MalmquistVD.lean)
- [Audit and release gates](AUDIT.md)
- [Exact R39 regression](verification/check_r39.py)

Historical R23–R37 manuscripts and notes are retained for transparency; model-theoretic and multivariable cancellation arguments in those versions are superseded.

## Verified results

- [R36 core run 49748650355](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49748650355): build and axiom audit passed, 25 named theorems, 51 audited declarations, standard axioms only.
- [R36 ProjectVD run 49748437377](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49748437377): passed; the target proposition is defined, not proved.
- [R39 PDF run 49751326343](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49751326343): success.
- [R39 core run 49751550421](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49751550421): new root-of-unity and Vandermonde lemmas; consult actual status.
- [R40 PDF run 49752057565](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49752057565): consult actual status.
- R39 exact local checks: 126 determinants, dependent triple, 10,285 eligible dimension inequalities. These are regressions, not a proof of the conjecture.

## Reproduction

Core: install elan, then `lake update`, `lake exe cache get`, `lake build`, `lake env lean MalmquistCore.lean`. The bridge uses a separate pinned ProjectVD toolchain (commit bf7151e8b2e7a0d878a3e3c0d9bc70c9b0e2f121) and its dedicated workflow. Python: install requirements and run the existing scripts under tests/ and `python verification/check_r39.py`. TeX: `latexmk -pdf paper/preprint.tex`.

## Release status

The classical argument is ready to be scrutinized by specialists. Full formalization of algebroid characteristics and logarithmic derivative, base descent, curve/local completion geometry, finite-cover Puiseux specialization and the final assembly are still missing. No independent review or historical priority determination has been completed. No journal/preprint-server submission or external communication has been made. The repository is public at the owner's request, not a certified breakthrough announcement.
