# R46–R48: reuse of existing formal geometry

16 December 2026. Dependency discovery and integration, not a proof of the complete Eremenko target.

## Pinned upstream proofs

1. Dean Cureton, Puiseux, Apache-2.0, https://github.com/deancureton/Puiseux at 73e78681d7bb78ddb202e29cb92ab3c16b723126 (Lean 4.33.0-rc1, Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1). The source contains PuiseuxSeries.isAlgClosed, PuiseuxSeries.isAlgClosure, exists_common_index and exists_root_mem_subfield, not just theorem statements. We have inspected these declarations. The project is credited in LeanPool as AI-assisted work directed and simplified by Cureton. No novelty claim is made for Newton–Puiseux.
2. Guanghao Li, Riemann–Roch for Function Fields, Apache-2.0, https://github.com/vaca22/riemann-roch-function-fields at dbca5beed1da77e2ecd1eec207d0451fa57e8aa6 (Lean 4.31.0). Its coordinate-free RRspace is the submodule of actual field elements satisfying valuation bounds at intrinsic places. The source contains riemann_ineq, riemann_roch, ell_eq_of_deg_ge and chartToPlace. The project reports kernel verification and AI assistance; our own audit has not yet run.
3. LeanPool, https://github.com/LeanPool/lean-pool at 2a841d4689dc29eaf48e9387c22d2f1cdadf2af1 (Lean v4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Both projects are present as actual imported modules. This common pin is used to compile both of our bridge sources in a single Lean file.

The original proofs are fetched by immutable commit; no code from the upstream projects has been copied into this repository. Attribution and upstream licenses remain intact.

## New bridge statements

- complex_local_algebraic_closure: the genuine Puiseux field over C is an algebraic closure of the genuine Laurent-series field.
- finite_common_denominator: any finite set of Puiseux series has a common positive denominator.
- every_monic_has_puiseux_root: a nonconstant monic polynomial over C((q)) has a root in that subfield.
- local_extension_embeds and extend_local_coefficient_embedding: embeddings into the local algebraic closure exist and extend across algebraic towers.
- single_place_dimension_lower: Riemann inequality on the actual divisor mP, with degree(P)=1 as a hypothesis.
- actual_rr_kernel: an actual linear map on an intrinsic Riemann–Roch space has kernel dimension greater than one whenever its number of rows is below the Riemann lower bound minus one. The coefficient/jet map itself still must be constructed.

The last theorem uses an actual RRspace, not a stipulated formula for the dimension of an abstract vector space. The residue degree hypothesis of the single-place specialization and the choice of a rational-function chart must still be discharged in the application. These statements have been submitted to CI, not verified by our own build yet.

## Workflow evidence at time of writing

- R44 core 49756500005: queued.
- R44 ProjectVD coefficient bridge 49756655624: queued.
- R45 PDF 49756911437: queued.
- Latest Riemann–Roch bridge 49758331022: queued.
- Latest Newton–Puiseux bridge 49758414517: queued.
- Combined local algebra bridge 49758501977: queued.

The new builds audit transitive axiom dependencies of the imported proofs and our wrappers. No green status is claimed without the actual run conclusion. The most recent previously verified core is R36 (25 named theorems; 51 audited declarations), and R36 ProjectVD; R40 is the previously verified PDF build.

## Remaining integration

The two local-algebra bridges now have a common prospective toolchain (LeanPool v4.36); ProjectVD is still on v4.37 and the original core is on v4.19. Separate green jobs would not imply a single assembled proof. Next port the core and analytic bridge to one compatible pin, build the local meromorphic Laurent expansion homomorphism, coefficient derivation and ramification rotation maps, prove the actual RR coefficient/jet map and specialization of the chosen polar coordinate, then discharge the base-descent and minimal-conjugate-degree arguments and algebroid proximity/exceptional growth estimates in the same environment. No theorem proving EremenkoTarget is present.

The classical R45 candidate is suitable for specialist scrutiny, not a certified breakthrough. No independent review, priority determination or external submission has been completed.
