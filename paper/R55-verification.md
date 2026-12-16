# R55 — verified checkpoint and exact remaining dependencies

16 December 2026. Internal review of the proposed proof, not an independent referee report.

## Verified commits and runs

- R49 core commit 4645a6323ab1a944d8f5091d95e603124ed7c526, run 49774078151: both jobs completed successfully. 35 unique named MalmquistCore theorem axiom reports; all only standard axioms. The primitive coefficient recursion and its regularity over a fixed stable subring, Laurent cyclic trace, Vandermonde moment identity and affine-power separation are checked.
- R44 ProjectVD run 49756655624: success; both actual algebroid small fields are characterized by the minimal-polynomial coefficient growth conditions. The target is defined but not proved.
- R47 Riemann-Roch run 49758331022: success; all six printed theorems use only standard axioms, including the actual RRspace kernel.
- R49 combined local algebra run 49774092451: success; fourteen axiom reports including five Puiseux wrappers, two RR wrappers, and seven upstream declarations, all standard axioms. Both theories are now checked together on v4.36.
- R51 PDF run 49774634969: success; manuscript includes the minimal-polynomial descent proof.
- R52 run 49774741901: both jobs completed successfully, 38 unique named theorem axiom reports, standard axioms only.
- R53 ProjectVD run 49774792245: failed only in the nil case of the split-product lemma, due to a looping simp rule. The two R50 membership statements and the linear-factor Gauss norm lemma printed only standard axioms. R55 replaced the looping simp with explicit rewrites, commit ca6b8d23f5a2fd3d4d4dc47288c8c182e9b57a29, new run 49775205728 in progress at last check.
- R54 full toolchain integration experiment 49774986492: in progress at last check. This uses a root Mathlib pin matching ProjectVD v4.37 and rebuilds the two LeanPool libraries from source. It also attempts to port the v4.19 core. No success asserted.

Axioms permitted: propext, Classical.choice, Quot.sound. Reports from failed jobs are not treated as an overall green build; a failed theorem may contain sorryAx even when its source contains no explicit sorry.

## Classical mathematical progress

R51 replaces descent of the entire reduced fiber relation with equality of two minimal polynomials after a regular scalar extension, plus the intersection of independent coefficient copies over the original function field. See paper/R51-minpoly-descent.md. This removes a substantial algebraic-geometry proof dependency. It still uses compositum closure, global minimal index, base-change persistence and extension of places.

The R45 local-root proof reduces analytic geometry to finite Laurent/Puiseux roots. R53 implements the multiplicative Gauss norm identity for a split polynomial with its leading coefficient. It is an algebraic component of local pole counting, not a proof of the global characteristic comparison. The actual absolute value from a Puiseux valuation, logarithmic normalization, integration and Jensen comparison still have to be connected.

## Remaining obligations (not just administrative)

1. Unify all imports and port the old core, or use one compatible library pin. The R54 experiment may need API migration. Independent successful runs cannot be composed by merely listing them.
2. Construct the actual complex Laurent expansion homomorphism of the meromorphic function field at every base point; extend across algebraic fields; define derivation and normalized local valuation on the genuine Puiseux field. Prove specialization of the polar coordinate, full cyclic orbit, and finite exceptional list. Existing Newton–Puiseux and recurrence results do not prove this.
3. Construct the actual Laurent/Taylor coefficient map on the intrinsic RRspace, identify the polar place and its residue degree, and prove separation of the trace via the tuple-locus jet lemma or the differential finite-rank theorem R40. The rank-nullity and Vandermonde results are formalized but the geometric application is not.
4. Formalize compositum/finite descent, regular base-change degree preservation, the independent tensor-copy intersection and existence of a maximal Fuchsian subfield; formalize the minimal conjugate-degree argument. R51 removes the fiber-relation descent but not these remaining parts. Need prove that the formal valuation formulation is exactly the source local-ring condition.
5. Formalize the branch-averaged algebroid characteristic, Gauss/Jensen comparison, ordinary and algebroid logarithmic derivative estimate at two radii, uniform pole bounds and the finite exceptional-set count. ProjectVD supplies ordinary meromorphic results only. Also establish differential closure of actual growth fields for the chosen derivation, growth of z, and the good-radius sequence specialization.
6. Assemble all of these into a theorem of type MalmquistVD.EremenkoTarget, check it in the same environment, and audit the complete transitive axiom dependencies. No such theorem exists in this repository at this checkpoint.
7. Independent specialist review, historical priority and final author attribution/AI disclosure. Eremenko's list https://www.math.purdue.edu/~eremenko/uns1.html was checked on 16 December 2026 and still lists the generalization without a solution annotation. Targeted public searches did not locate a competing proof; this is not proof of priority. The complete historical 1941 text is still unavailable for comparison. No external submissions made.

## Release decision

GO for sharing the explicitly labeled R51 candidate with specialists for criticism. NO-GO for announcing an established solution or a fully formalized proof. No known counterexample to the R51 classical argument was found in the internal reread, but full correctness is not independently established. The exact final Lean theorem remains unproved. Do not equate any current build or count of theorems with proof of the conjecture.
