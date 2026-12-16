# R69 — verified checkpoint and exact formal-proof boundary

16 December 2026. Internal mathematical review, not an independent referee report.

## Verified changes

- R64 ProjectVD run 49786259554 completed successfully. The concrete meromorphic derivation on the quotient field, the algebraic extension derivation and actualAlgebroidDerivation_extends are kernel-checked. The printed dependencies of these declarations are propext, Classical.choice, Quot.sound only. This repairs the concrete algebra/differential instance diamond from R63 and does not assume the existence of the derivation.
- R65 manuscript run 49786438953 completed successfully. The consolidated classical candidate replaces exact projective algebroid normalization with two-sided monic coefficient height comparisons. Source: Eremenko's October 2026 note, Proposition 1, p. 3, and conjecture p. 4, both checked against page images; Valiron (1931), p. 24 and (20), p. 29. See R65-coefficient-height.md. The classical two-radius proof from R62 remains in the paper. Neither is fully formalized.
- Earlier verified milestones remain R52 (38 named core theorems), R49 combined local algebra (Newton–Puiseux and Riemann–Roch), R55 Gauss norm and coefficient field results, and R62 PDF.

## New source code submitted for verification, not yet certified

- R66 rrLaurentJetMap: a concrete linear map on the intrinsic RRspace, selecting Laurent coefficients of genuine algebra embeddings; a kernel dimension bound and existence of a nonzero function satisfying all selected coefficients. Existence and order compatibility of the expansions themselves remain hypotheses. R69 adds the degree-one specialization at intrinsic places over an algebraically closed base and corrects the exact namespace for the finrank-zero theorem. Latest RR run 49787170460, combined local-algebra run 49787170290.
- R67 explicit local migration of the pinned LeanPool checkout for the exact ProjectVD 4.36 Mathlib pin. The edits replace numeric subtype projections and a deprecated theorem alias; no proof is replaced by an axiom. Old runs 49774986492 and 49783706158 failed. Latest common toolchain run 49787170353. All imports still need to compile in one environment.
- R68 generic uniqueness of the algebraic extension derivation and concrete uniqueness of the derivation satisfying ExtendsMeromorphicDeriv; run 49786985309. R64 verifies existence and agreement; the new uniqueness statement needs its own build result.

At the last status check the latest RR, combined, ProjectVD uniqueness, and full-toolchain runs listed above were in progress. Do not treat them as successful before inspecting completion and axiom logs.

## Essential theorem-level work that remains

1. **One environment and exact source target.** Finish common build, port old core; prove equivalence of the valuation-subring formulation and the smooth-curve local-ring formulation for one-variable fields. R64 concrete derivation is checked, uniqueness R68 pending.
2. **Local expansions.** Construct the actual algebra homomorphism from MerField into C((q)) at each base point and from the curve function field into its local Laurent field, with compatibility of derivation and order. The library Newton–Puiseux theorem and RRspace coefficient-map source do not supply these maps by themselves. A route is to use the Taylor coefficient map of the analytic germ ring, then its fraction field; use meromorphic factorization into a power of q and an analytic unit, followed by the uniqueness of Laurent coefficients. For curve places use the discrete valuation completion with residue field equal to the algebraically closed base.
3. **Local specialization and trace.** Prove the finite R62 polynomial primitive/root estimates on an actual chart after specialization, the complete cyclic orbit of polar tuples, the finite exceptional list, and the R39 jet separation or R40 rank proof. The actual RR coefficient map is submitted but the geometric hypotheses are not discharged.
4. **Descent.** Complete Fuchsian restriction/compositum, finite and scalar descent with regular scalar-extension degree preservation and independent tensor-copy intersection, and the minimal-conjugate-degree argument. R51 removes the more complicated fiber-relation descent but not these tasks.
5. **Analysis.** Formalize the R65 comparison of coefficient heights with local-root proximity and pole counts, the R62 weaker logarithmic derivative estimate, sequential growth-field closure and good-radius construction on the actual field, and the final exceptional counting/proximity contradiction. Exact projective algebroid normalization, polynomial-variable Jensen/Mahler and global branched analytic covers are no longer required.
6. **Final theorem and audit.** A theorem of type MalmquistVD.EremenkoTarget, not a declaration of the proposition, must compile with all dependencies on one pin and no nonstandard assumptions. There is still no such proof in the repository. No numerical percentage of the proof is justified by the number of auxiliary theorems.
7. **Independent specialist scrutiny and publication.** The R65 manuscript is an explicit classical candidate. No independent review, priority determination, full-text historical comparison of Malmquist 1941, final author attribution, or journal submission has been completed.

## Release decision

GO for sharing the explicitly labeled R65 research manuscript with specialists. NO-GO for announcing an established solution or a fully formalized proof. No identified counterexample to the classical argument in this internal check establishes no more than that; it is not independent validation. The verified mathematical and software milestones above do not establish the final theorem.
