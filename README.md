# Eremenko–Malmquist conjecture

Research review draft R15 — 16 December 2026.

This project investigates Alexandre Eremenko's [October 2026 conjecture](https://www.math.purdue.edu/~eremenko/dvi/malm1.pdf) on first-order differential function fields embedded in the algebroid function field. The proposed classical proof uses Fuchsian descent, model-theoretic independence, symmetric cancellation, and Valiron's estimates.

**Status: candidate proof, not independently reviewed or fully formally verified.** Neither finite regression tests nor successful Lean builds of the arithmetic core establish the full conjecture. Do not cite this repository as a confirmed solution.

See `paper/manuscript.md` and `paper/R15-addendum.md` for the mathematical argument, `AUDIT.md` for the review obligations, and `MalmquistCore.lean` for the limited Lean scope. No external submission has been made.

Reproduction: install the pinned Lean toolchain using elan, run `lake update`, `lake exe cache get`, and `lake build`. For Python: `python -m pip install -r requirements.txt`, then `python tests/check_core.py`.

No publication or licensing decision is implied by this research draft. Author attribution and AI-use disclosure should be determined before any release.

## CI

The workflow `research.yml` runs only when the repository is public to avoid consuming private-repository minutes. After changing visibility, open Actions → Research checks → Run workflow (or push a commit). The two jobs check Lean arithmetic fragments and Python regression tests; neither formalizes the conjecture. The toolchain is pinned to Lean and mathlib v4.19.0. No green run is claimed until GitHub reports success.
