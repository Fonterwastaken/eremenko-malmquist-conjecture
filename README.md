# Eremenko–Malmquist conjecture

**R19 research review draft — 16 December 2026.**

This project investigates Alexandre Eremenko's [October 2026 conjecture](https://www.math.purdue.edu/~eremenko/dvi/malm1.pdf). It presents a candidate classical proof using Fuchsian descent, order-one model theory, symmetric Puiseux cancellation and Valiron's algebroid estimates.

**Not an independently verified solution.** The full analytic and model-theoretic proof is not formalized in Lean. Do not equate green CI for the limited core with verification of the full conjecture. The draft was developed with AI assistance; final author attribution and disclosure require review.

## Research and reproducibility

* [Consolidated typeset manuscript](paper/preprint.tex)
* [Expanded Markdown proof](paper/manuscript.md)
* [Technical audit R16](paper/R16-audit.md)
* [Reduced cancellation space](paper/R15-addendum.md)
* [Publication gates](AUDIT.md)
* [Lean arithmetic and linear algebra](MalmquistCore.lean)
* [Exact regression checks](tests/)

The public GitHub Actions workflow builds the Lean core and runs the Python checks. A separate workflow compiles the typeset review draft as a PDF artifact. All public status claims must be checked against the actual Actions logs. The first public regression job (run 49738953124) passed all three Python scripts. The Lean job initially stopped before checking any theorem because a Lake manifest was missing; R19 adds dependency resolution before the Lean action. Compilation and the axiom audit must be confirmed from the new run.

For local reproduction, install elan and the pinned Lean toolchain, then run `lake update`, `lake exe cache get`, `lake build` and `lake env lean MalmquistCore.lean`. Python: `python -m pip install -r requirements.txt`; run `python tests/check_core.py`, `python tests/check_r15.py`, and `python tests/check_r17.py`. TeX: `latexmk -pdf paper/preprint.tex`.

The repository is public at the owner's request. No journal, preprint server, or researcher submission has been made. No priority claim, final release or licensing decision is implied.
