# Eremenko–Malmquist conjecture

**R23 research review draft — 16 December 2026.**

This project investigates Alexandre Eremenko's [October 2026 conjecture](https://www.math.purdue.edu/~eremenko/dvi/malm1.pdf). It presents a candidate classical proof using Fuchsian descent, order-one model theory, symmetric Puiseux cancellation and Valiron's algebroid estimates.

**Not an independently verified solution.** The full analytic and model-theoretic proof is not formalized in Lean. Do not equate green CI for the limited core with verification of the full conjecture. The draft was developed with AI assistance; final author attribution and disclosure require review.

## Research and reproducibility

* [Consolidated typeset manuscript](paper/preprint.tex)
* [Expanded Markdown proof](paper/manuscript.md)
* [Technical audit R16](paper/R16-audit.md)
* [Reduced cancellation space](paper/R15-addendum.md)
* [R23 proof audit and remaining dependencies](paper/R23-proof-audit.md)
* [Publication gates](AUDIT.md)
* [Lean arithmetic, linear algebra, real analysis, valuations and differential algebra](MalmquistCore.lean)
* [Exact regression checks](tests/)

The public GitHub Actions workflow builds the Lean core and runs the Python checks. A separate workflow compiles the typeset review draft as a PDF artifact. All public status claims must be checked against the actual Actions logs. The first public regression job (run 49738953124) passed all three Python scripts. The Lean job initially stopped before checking any theorem because a Lake manifest was missing; R19 adds dependency resolution before the Lean action. The R19 and R22 runs subsequently passed compilation and axiom checks.

For local reproduction, install elan and the pinned Lean toolchain, then run `lake update`, `lake exe cache get`, `lake build` and `lake env lean MalmquistCore.lean`. Python: `python -m pip install -r requirements.txt`; run `python tests/check_core.py`, `python tests/check_r15.py`, and `python tests/check_r17.py`. TeX: `latexmk -pdf paper/preprint.tex`.

The repository is public at the owner's request. No journal, preprint server, or researcher submission has been made. No priority claim, final release or licensing decision is implied.

## Verified milestones

- R19: Lean build and axiom audit passed for eight named theorems ([run 49739234114](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49739234114)); only standard Lean axioms were reported.
- R22: updated review manuscript compiled and PDF artifact uploaded ([run 49740345603](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49740345603)).
- R22: all 15 named theorems compiled and the axiom audit passed ([run 49740296090](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49740296090)); the separate R22 run certifies these additions, not the full conjecture.

The full conjecture has not been formalized. The independent specialist review and full-text historical comparison remain outstanding.
