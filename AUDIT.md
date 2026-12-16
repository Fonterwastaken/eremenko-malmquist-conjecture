# R69 publication gates — 16 December 2026

**Candidate full classical argument; not a verified solution.** Internal mathematical audit, not an independent referee report.

| Gate | State |
| --- | --- |
| Exact source statement | checked against Eremenko's October 2026 note |
| Meromorphic growth-field bridge and target proposition definition | passed R36 CI; definition is not a proof |
| Algebroid height normalization and logarithmic derivative | R45 local-root formulation removes global analytic cover dependency; local analytic proof not fully formalized |
| Sequential small field | R43–R44 coefficient-membership theorems submitted to CI; full analytic characteristic equivalence remains unproved in Lean |
| Fuchsian compositum/finite descent | classical proof; actual Laurent-order core passed R36 CI |
| Algebraic base descent | R28 proof; not fully formalized |
| Minimal conjugate degree | classical argument, pairwise independence only |
| Model-theoretic independence | **removed**, R39 finite-jet separation; alternative R40 additive-relation rank proof |
| Puiseux specialization and finite exceptional locus | R44 triangular recursion and R45 local-root argument; actual specialization and Newton–Puiseux not fully formalized |
| Trace cancellation and separation | R38–R39 classical proof; new Lean root-of-unity and Vandermonde core submitted to CI |
| Growth contradiction | classical argument, analytic/geometric Lean assembly outstanding |
| R36 core CI | passed, run 49748650355, 25 named theorems, 51 audited declarations |
| R39 core CI | run 49751550421, Python passed, Lean failed three elaboration checks; R41 fixes submitted |
| R39 manuscript | PDF successfully compiled, run 49751326343 |
| R40 manuscript | PDF successfully compiled, run 49752057565 |
| Independent specialist review | not completed |
| Priority and original 1941 text | not established; source unavailable for full-text comparison |
| Final authorship and AI disclosure | not approved |
| Exact theorem EremenkoTarget in Lean | definition only; no proof |
| Journal/preprint submission | not performed |

## Critical changes

R39 removes the need to invoke Hrushovski's order-one dichotomy: pairwise independence supplies pairwise independent cotangent directions at a smooth point of the tuple locus. Finite jet conditions and a Vandermonde system separate the trace from the small field. R40 gives a second proof using field derivations and a uniform bound n(n−1) on the space of additive relations. These are standard-style algebraic arguments related to classical web geometry; novelty is not claimed for general finite-rank methods.

R40 also makes explicit the total good-radius displacement bound 3/T(s_j,x), sufficient for B⊂S. The current classical candidate is consolidated in paper/preprint.tex (R45). No unresolved conjecture is invoked as an intermediate lemma in the written argument; its correctness is still subject to specialist scrutiny, particularly base descent and the analytic specialization/growth estimates.

## Reproducibility

- [Verified R36 core](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49748650355): 25 printed named theorems; 51 declarations audited, only propext, Classical.choice, Quot.sound.
- [Verified R36 ProjectVD bridge](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49748437377): genuine meromorphic field and target definition.
- [R39 Lean and regression](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49751550421): three Lean errors, fixed in R41; regression passed.
- [R39 PDF](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49751326343): success.
- Local exact checks: 126 nonzero Vandermonde determinants, dependent triple regression, and 10,285 eligible dimension inequalities (verification/check_r39.py).
- [R40 PDF](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49752057565): success.

**Release decision:** suitable for specialist review as an explicit candidate, not an announcement of a verified breakthrough. A green build of the limited core cannot establish the conjecture. No external submission has been made.

## R45 current release boundary

- [R44 core](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49756500005): queued at last check. Contains new cyclic Laurent trace and formal primitive coefficient recursion; not yet certified.
- [R44 bridge](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49756655624): queued at last check. Contains minimal-polynomial coefficient characterizations of both growth fields; not yet certified.
- [R45 manuscript](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49756911437): queued at last check. New local-root presentation avoids global analytic-cover formalization.
- Exact R44 local regression: 100 identities and regularity checks passed; reproducible code and actual output in paper/R44-primitive-recursion.md.

Outstanding for full Lean proof: local Newton–Puiseux or equivalent tame valued extension theory; algebraic base descent and minimal-degree fixed-field argument; curve local geometry and jet separation or algebraic rank proof; identification of local-root characteristic with the meromorphic coefficient characteristic; algebroid two-radius logarithmic derivative; proof of all exceptional-set and proximity bounds and final exact target assembly. This is not a finite list of already-proved Lean obligations. The classical argument still needs independent expert review. No external submission or breakthrough claim has been made.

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

## R77 checkpoint (supersedes earlier status notes)

- [R77 local expansion and verification](paper/R77-local-expansion-and-verification.md): classical residue-extraction lemma and order compatibility; R75/R76 Lean source is submitted, not yet certified.
- [R76 core](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49790790658): regression passed; Lean job in progress at last check.
- [R77 RR bridge](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49791014863), [combined local algebra](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49791014813), [full integration](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49791014897): in progress at last check. Prior R74 RR failed on a non-definitional algebraMap representation; R77 uses the actual Mathlib C equality theorem.
- Exact release gate remains NO-GO: the actual final proof source unified/MalmquistProof.lean is absent. Full target, specialist review and priority verification are not complete. Do not announce a certified breakthrough.
