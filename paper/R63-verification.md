# R63 checkpoint — finite local jets, genuine differential fields, exact release boundary

16 December 2026. Internal review of the proposed proof, not an independent referee report.

## What is actually checked
- R52 main core: 38 named theorems; run 49774741901 passed.
- R49 combined Puiseux/Riemann-Roch: run 49774092451 passed.
- R55 ProjectVD: run 49775205728 passed. It includes the actual growth-field membership and exclusion criteria and the split-polynomial Gauss norm identity (with leading coefficient). All printed declarations use only standard Lean axioms.
- R51 PDF: run 49774634969 passed.
- R60 ProjectVD run 49783493567 failed. Its logs nevertheless show standard axioms only for the actual meromorphic additive valuation, its finite order and representative identity, the logarithmic derivative order, derivative representative/addition, the generic algebraic derivative candidate's agreement with finite extensions and additivity/Leibniz rules, and the generic algebraic extension derivation. The overall run is NOT green; the concrete meromorphic Leibniz proof, extension agreement and concrete algebroid instantiation still failed. R63 corrects the germ filter, explicit intermediate-field typing and differential instance diamond and supplies characteristic zero. It requires a fresh build.
- R54 unified Lean 4.37 attempt 49774986492 failed due to upstream API changes. R56 Lean 4.36 attempt 49782711682 resolved dependencies but failed because the LeanPool Mathlib revision lacks two lemmas needed by ProjectVD. R61 pins the exact Mathlib revision from ProjectVD's 4.36 manifest instead; run 49783706158 in progress at last check. This is still an experiment.
- R62 PDF run 49783962013 in progress at last check.

## Mathematical changes
R62 replaces the full infinite-series specialization with a finite-jet proof; see paper/R62-finite-jet-specialization.md and the consolidated preprint. The leading exponent of a polar tuple follows from d(t^e)/dq=e b. Two tuples with the same leading coefficient would give incompatible derivative-order inequalities. A finite polynomial h satisfies Dh-1 in t^(N+1-e) O_P, and a finite polynomial W satisfies W^e-h in t^(N+1) O_P. For a polar tuple W agrees with the matching e-th root of q to order at least (N-e+2)/e. With N=e+k, all differences of inverse powers through order k are regular. This suffices for the trace cancellation and removes the infinite substituted-series chain rule and simultaneous specialization of infinitely many coefficients. It does NOT remove the need for the etale local chart, finite spreading out, and local Puiseux field embeddings.

The R59 generic algebraic derivative construction patches finite-dimensional differential algebras using the explicit minimal-polynomial formula. It does not stipulate a derivation on the algebraic extension. The concrete instance and agreement with complex differentiation still require successful verification of R63.

## Remaining essential dependencies
1. Full unified compile (or a proved transport between identical formal definitions), and fully checked concrete algebroid derivation.
2. Actual meromorphic-to-local Laurent/Puiseux embedding, normalized valuation/derivation and finite-jet specialization theorem R62. Its finite identities simplify but do not discharge this obligation.
3. Actual trace coefficient/jet map on the Riemann-Roch space and trace separation on the tuple locus (or the algebraic finite-rank proof); current dimension and Vandermonde certificates alone are insufficient.
4. Full Fuchsian restriction/compositum, finite and scalar descent including degree preservation and tensor-copy intersection, minimal conjugate degree, exact agreement with the source local-ring definition.
5. The analytic comparison of the normalized algebroid characteristic with local-root sums and the two-radius algebroid logarithmic derivative estimate, plus growth contradiction with exceptional counting. The Gauss norm identity and meromorphic additive valuation are partial components only.
6. A closed Lean theorem of type MalmquistVD.EremenkoTarget, with the full transitive dependencies audited. There is no such theorem yet.
7. Independent specialist review, original 1941 text and priority comparison, final attribution/AI disclosure.

The exact statement and Proposition 1 have been rechecked against Eremenko's October 5, 2026 note, pp. 3-4 (https://www.math.purdue.edu/~eremenko/dvi/malm1.pdf). The target is a definition, not a proof. No independent review or external submission has been performed. No announcement of a confirmed breakthrough is justified. The R62 manuscript is an explicitly labeled classical candidate for specialist scrutiny.
