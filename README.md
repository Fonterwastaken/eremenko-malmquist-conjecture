# Eremenko–Malmquist conjecture

**R69 formalization checkpoint (R65 classical manuscript) — 16 December 2026.**

This repository investigates the conjecture in Alexandre Eremenko's [October 2026 note](https://www.math.purdue.edu/~eremenko/dvi/malm1.pdf). It now contains a candidate classical proof using Fuchsian descent, minimal conjugate degree, finite-jet separation of pairwise independent conjugates, cyclic trace cancellation and algebroid growth estimates. R39 eliminates the previous dependence on differential model theory. R40 gives an alternative algebraic separation argument via a finite-rank bound for additive relations.

**Not an independently verified solution.** The exact target is defined in Lean but not proved there. The proof was developed with AI assistance; final attribution and disclosure require review.

## Current files

- [Consolidated classical manuscript (R65)](paper/preprint.tex)
- [R39 finite-jet trace separation](paper/R39-jet-trace-separation.md)
- [R40 algebraic finite-rank alternative](paper/R40-algebraic-trace-rank.md)
- [R44 triangular primitive recursion](paper/R44-primitive-recursion.md)
- [R45 local-root characteristic and exceptional set](paper/R45-local-root-characteristic.md)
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
- [R39 core run 49751550421](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49751550421): failed on three elaboration errors; repaired in R41.
- [R40 PDF run 49752057565](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49752057565): success.
- R39 exact local checks: 126 determinants, dependent triple, 10,285 eligible dimension inequalities. These are regressions, not a proof of the conjecture.

## Reproduction

Core: install elan, then `lake update`, `lake exe cache get`, `lake build`, `lake env lean MalmquistCore.lean`. The bridge uses a separate pinned ProjectVD toolchain (commit bf7151e8b2e7a0d878a3e3c0d9bc70c9b0e2f121) and its dedicated workflow. Python: install requirements and run the existing scripts under tests/ and `python verification/check_r39.py`. TeX: `latexmk -pdf paper/preprint.tex`.

## Release status

The classical argument is ready to be scrutinized by specialists. Full formalization of algebroid characteristics and logarithmic derivative, base descent, curve/local completion geometry, finite-cover Puiseux specialization and the final assembly are still missing. No independent review or historical priority determination has been completed. No journal/preprint-server submission or external communication has been made. The repository is public at the owner's request, not a certified breakthrough announcement.

## R41–R45 verification

- R41 repaired the missing division-positivity arguments and the Vandermonde dot-product rewrite from the failed R39 run.
- R42 implements cyclic rotations and regularity of their trace on actual Laurent series.
- R43–R44 add the algebraic-closure characterization by minimal-polynomial coefficients for the sequential and original phi-growth fields. The new bridge run [49756655624](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49756655624) was queued at the last check; no new green status is claimed.
- R44 implements the triangular coefficient recursion for a formal primitive and regularity over a fixed derivation-stable subring. Exact local SymPy regression passed 100 coefficient identities and regularity checks; see the R44 note. The latest core run [49756500005](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49756500005) was queued at the last check. Core CI now ignores changes to the separate ProjectVD bridge and includes the R39 regression script.
- R45 replaces global analytic cover constructions by local Puiseux root valuations and finite embedding averages, with an exceptional set defined directly by finitely many small meromorphic coefficients. The new PDF run [49756911437](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49756911437) was queued at the last check.

Last verified baseline remains the R36 core (25 named theorems) and the R36 bridge. Full Lean verification and independent specialist review are not complete. The R45 manuscript is a classical research candidate, not an announced or certified solution.

## R46–R48 library integration

- [Formal library integration note](paper/R48-formal-library-integration.md): pinned Newton–Puiseux and intrinsic Riemann–Roch source proofs, bridge statements and exact verification boundary.
- [Puiseux bridge](puiseux-bridge/MalmquistPuiseux.lean), [run 49758414517](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49758414517): queued at last check.
- [Riemann–Roch bridge](rr-bridge/MalmquistRR.lean), [run 49758331022](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49758331022): queued at last check.
- [Unified local algebra run 49758501977](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49758501977): queued at last check. Both bridge sources are compiled in one file against pinned LeanPool v4.36. This is not yet a unified build with ProjectVD or the old core.

The external projects have substantive proof code, but our imported proofs and new wrappers still require CI confirmation. No new verified-theorem count is claimed. The exact conjecture remains unproved in Lean; the classical argument awaits independent review. The previous no-go decision for a certified breakthrough remains unchanged.

## Current R55 checkpoint (supersedes earlier queued-status notes)

- [R51 manuscript](paper/preprint.tex), [minimal-polynomial descent](paper/R51-minpoly-descent.md), [R55 exact verification and outstanding obligations](paper/R55-verification.md).
- [R49 core 49774078151](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49774078151): 35 unique named theorems checked; both jobs successful.
- [R44 VD 49756655624](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49756655624): successful; actual minimal-coefficient membership theorems.
- [R49 combined local algebra 49774092451](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49774092451): success, 14 printed axiom reports, standard axioms only.
- [R51 PDF 49774634969](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49774634969): success.
- [R52 core 49774741901](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49774741901): both jobs passed; 38 named theorems with standard axioms only.
- [R55 VD 49775205728](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49775205728): in progress after correcting R53's Gauss-product simp loop.
- [R54 full integration experiment 49774986492](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49774986492): in progress, no compatibility claim.

The exact EremenkoTarget is still a definition with no proof. Independent review and priority verification remain outstanding. R51 is a candidate classical proof for expert review, not a certified breakthrough. No external submission has been made.

## Current R63 checkpoint (supersedes prior status notes)

- [R62 finite-jet specialization](paper/R62-finite-jet-specialization.md) and [consolidated manuscript](paper/preprint.tex): finite polynomial primitive and root; no infinite-series specialization. PDF run [49783962013](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49783962013) in progress at last check.
- [R55 ProjectVD](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49775205728) passed, including the split-product Gauss norm identity.
- [R60 ProjectVD](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49783493567) failed on concrete differential field elaboration. Generic algebraic extension derivation and actual meromorphic valuation printed standard axioms only. R63 corrections submitted, not yet verified.
- [R56 unified build](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49782711682) failed on missing lemmas in the selected Mathlib revision; [R61 build](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49783706158) uses the ProjectVD 4.36 manifest pin and remains in progress at last check.
- [R63 verification and remaining obligations](paper/R63-verification.md).

Full EremenkoTarget remains unproved in Lean. No breakthrough announcement, independent review, priority determination or external submission has been completed.

## Current R69 checkpoint (supersedes earlier status notes)

- [R64 ProjectVD run 49786259554](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49786259554): success, concrete meromorphic and algebroid derivations and extension agreement audited.
- [R65 manuscript](paper/preprint.tex), [coefficient-height simplification](paper/R65-coefficient-height.md), [PDF run 49786438953](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49786438953): success.
- [R69 RR run 49787170460](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49787170460): in progress at last check; actual Laurent coefficient map and degree-one proof submitted.
- [R68 derivation uniqueness run 49786985309](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49786985309): in progress at last check.
- [Common integration run 49787170353](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49787170353): in progress after explicit local API migrations of the pinned dependency.
- [R69 verified checkpoint and exact outstanding theorem dependencies](paper/R69-verification.md).

Full EremenkoTarget remains unproved in Lean. No independent review, priority determination or external submission has been completed. Do not announce a certified solution.

## Current R74 checkpoint (supersedes earlier status notes)

- [R68 actual derivation uniqueness — verified](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49786985309).
- [R74 exact checkpoint](paper/R74-verification.md): inverse-power valuation estimates, stable-subring proof, repaired CI failures, and fundamental open obligations.
- [Exact target release checker](unified/check_final_proof.py): fail-closed until an actual final proof is supplied. This is not a solution of EremenkoTarget.
- [R72 core run](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49789641140): regression passed; core failed two inclusion elaborations, repaired in R74. The three inverse-jet results and the generated-subring stability theorem printed standard axioms only.
- [R73 RR run](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49789918995) and [full integration run](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49790202736): in progress at last check.

The full conjecture has not been proved in Lean. No first-priority or verified-breakthrough claim is justified.

## R77 checkpoint (supersedes earlier status notes)

- [R77 local expansion and verification](paper/R77-local-expansion-and-verification.md): classical residue-extraction lemma and order compatibility; R75/R76 Lean source is submitted, not yet certified.
- [R76 core](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49790790658): regression passed; Lean job in progress at last check.
- [R77 RR bridge](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49791014863), [combined local algebra](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49791014813), [full integration](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49791014897): in progress at last check. Prior R74 RR failed on a non-definitional algebraMap representation; R77 uses the actual Mathlib C equality theorem.
- Exact release gate remains NO-GO: the actual final proof source unified/MalmquistProof.lean is absent. Full target, specialist review and priority verification are not complete. Do not announce a certified breakthrough.

## R83 checkpoint (16 December 2026)

- [R83 supplement](paper/R83-base-change-and-good-germs.md): explicit scalar extension of stable affine rings, degree preservation, valuation/local-ring equivalence, and finite good-germ specialization. [R83 manuscript](paper/preprint.tex) includes the scalar regularity and finite coefficient Galois permutation arguments.
- Confirmed successful [core](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49810720242), [ProjectVD](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49810481309), [RR](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49810385142), and [R81 PDF](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49811424021) at their respective commits.
- R82 fixes an explicit type inference error in Puiseux place extension. Fresh [Puiseux](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49814357441), [local algebra](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49814357538), [full integration](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49814357324) runs were in progress at last observation; not certified green.
- The exact final proof remains absent. Full source-statement equivalence in Lean, analytic and geometric assembly, independent review and priority verification remain open. No certified breakthrough announcement is justified.

## R87 checkpoint (16 December 2026)

- Verified since R83: [Newton–Puiseux](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49814357441), [unified local algebra](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49814357538), [R83 PDF](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49814696529). In [full integration run](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49814357324) the three combined bridges compiled; old core migration failed.
- R84 adds an explicit Mathlib 4.36 core port. R85–R87 add actual valuation restriction, finite logarithmic root-count bounds, and a general valuation extension theorem derived from the upstream local domination theorem. The latter simplifies the classical manuscript. [Detailed checkpoint](paper/R87-integration-and-valuation-descent.md).
- Fresh [integration](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49840874961), [ProjectVD](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49840875073), [R87 PDF](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49840932901) not yet certified at last check.
- Exact theorem source remains absent; the mathematical assembly and independent review remain open. No verified breakthrough announcement.

## R90 checkpoint (16 December 2026)

- Confirmed successful [R85 VD](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49840518847), [R86 VD](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49840688401), and [R87 PDF](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49840932901). R88 fixes the four core migration errors, and R90 fixes the explicit unit-reflection argument identified by R88 CI.
- R89–R90 submit actual two-radius derivative characteristic estimates and a sequential-smallness transfer lemma. The manuscript now proves the degree-normalized equivalence of projective and local-root characteristics, including the origin and positive-half-line conventions in Eremenko's original note. [R90 audit](paper/R90-normalization-and-analytic-bridge.md).
- New builds are not claimed verified until they complete. The exact final proof source unified/MalmquistProof.lean remains absent. Full formalization, independent review and priority verification remain open; do not announce a certified breakthrough.

## R96 checkpoint (16 December 2026)

- [R91 ProjectVD](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49896448800) completed successfully, including unconditional valuation extension/restriction, meromorphic characteristic derivative inequalities and sequential smallness stability under the explicit radius conditions. All corresponding transitive axiom reports contain only the standard permitted axioms.
- R92 now distinguishes auxiliary verification from the independent exact theorem release check. R93–R96 submit actual meromorphic and algebroid differential-field closure and the scaled-radius error estimates. R95 adds a classical reduction from an arbitrary transcendence-degree-one differential field to a finitely generated differential subfield.
- [R96 release checkpoint and remaining obligations](paper/R96-release-checkpoint.md). [Latest VD](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49897235309), [unified CI](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49897235519), [R95 manuscript](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49897116911) must be checked before declaring these new results verified.
- No exact final proof, independent review or verified breakthrough announcement yet.

## R103 checkpoint (16 December 2026)

- [R96 VD](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49897235309) and [R97 unified](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49905223258) passed including the combined core axiom audit. The exact final gate still reports NO-GO.
- R98–R103 add actual intrinsic place embeddings, coherent RR jets, finite local derivative-bound lemmas and the stable local subring generating the Fuchsian compositum. The first R98 geometry build failed at an explicit coercion, corrected in R102. The latest geometry build [49907470491](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49907470491) remains to be verified.
- [R100 manuscript](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49906888027) PDF compiled; it replaces infinite Laurent differentiation with a finite local derivative bound. [Detailed R103 checkpoint](paper/R103-geometric-integration-checkpoint.md).
- The exact final proof source, source-equivalence audit, independent review and publication remain open. No certified breakthrough is asserted.

## Licensing

Original project software and verification code: [Apache-2.0](LICENSE). Original project-authored research text, diagrams, and documentation for which the project controls rights: [CC BY 4.0](CONTENT-LICENSE.md). Third-party works and imported material retain their own licenses and attribution; see [NOTICE](NOTICE). Licensing is not independent validation or a publication-status change.
