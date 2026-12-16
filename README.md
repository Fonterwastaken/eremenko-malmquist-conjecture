# Eremenko–Malmquist conjecture

**R37 research review draft — 16 December 2026.**

This project investigates Alexandre Eremenko's [October 2026 conjecture](https://www.math.purdue.edu/~eremenko/dvi/malm1.pdf). It presents a candidate classical proof using Fuchsian descent, order-one model theory, ordered-cycle Puiseux cancellation and an elementary weaker algebroid logarithmic derivative estimate. R25–R31 reduce several classical dependencies without claiming a new proof of Hrushovski's dichotomy.

**Not an independently verified solution.** The full analytic and model-theoretic proof is not formalized in Lean. Do not equate green CI for the limited core with verification of the full conjecture. The draft was developed with AI assistance; final author attribution and disclosure require review.

## Research and reproducibility

* [Consolidated typeset manuscript](paper/preprint.tex)
* [Earlier Markdown proof (archival R23)](paper/manuscript.md)
* [R25: local regularity and logarithmic derivative](paper/R25-fundamental-reductions.md)
* [R28: algebraic base descent](paper/R28-base-descent.md)
* [R29: integral-basis one-pole argument](paper/R29-one-pole.md)
* [R31: characteristic normalization and degree-two case](paper/R31-normalization-and-low-degree.md)
* [R35: ordered-cycle cancellation](paper/R35-ordered-cancellation.md)
* [R37: rank obstruction](paper/R37-rank-obstruction.md)
* [Separate ProjectVD Lean bridge](vd-bridge/MalmquistVD.lean)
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

## R25–R37 status

The consolidated R35 manuscript is the current classical candidate. The one-pole construction avoids full Riemann–Roch; base descent no longer uses DCF saturation. The general conjugate independence step still uses Hrushovski's order-one dichotomy. The low-degree case and the R37 rank obstruction explain when this dependency is unnecessary. R35 removes the symmetric-power construction in favor of a full polynomial coefficient space and simultaneous ordered-cycle constraints.

- R31 PDF build passed ([run 49746003649](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49746003649)).
- R32 ProjectVD meromorphic bridge passed ([run 49746392832](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49746392832)); this is not the multivalued analytic estimate. ProjectVD is pinned at `bf7151e8b2e7a0d878a3e3c0d9bc70c9b0e2f121` on a separate Lean toolchain.
- R35 PDF build passed ([run 49748038105](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49748038105)). R35 core CI found two errors in the new polynomial-lifting proof; R36 fixes both and starts [run 49748650355](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49748650355). This run was queued at the last check; it must not be reported as passed without inspecting its conclusion.
- R36 defines the intended Eremenko proposition on the actual meromorphic/algebroid ambient field, with valuation-ring regularity. This is a definition, not a proof or a verified equivalence with the original formulation. Its bridge build [run 49748437377](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49748437377) was queued at the last check.

**Publication decision:** ready to share as a candidate proof for specialist scrutiny, not ready to announce a verified solution. No independent review, full formal proof, or priority determination has been completed. No submission or external communication has been made.
