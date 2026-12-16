# R74 — exact verification checkpoint (16 December 2026)

This is an internal research checkpoint, not a referee report or a certified solution.

## Verified evidence

- R68 ProjectVD run 49786985309 succeeded. The actual derivation on the algebraic closure of the meromorphic function field extends the complex derivative and is unique; both new uniqueness theorems use only propext, Classical.choice, Quot.sound.
- R65 manuscript PDF run 49786438953 succeeded. Its classical candidate remains the consolidated argument.
- R52 main core (38 named theorems), R49 combined Puiseux/Riemann-Roch, and R55 Gauss norm/field-membership theorems remain verified at their respective earlier commits.
- R72 core run 49789641140 had a successful regression job but failed its Lean build solely on the two subring-sup inclusion expressions. The actual axiom reports for valuation_pow_sub_bound, valuation_inverse_power_regular, valuation_inverse_jet_regular, and derivation_stable_subring_closure show only standard axioms. The failed derivation_stable_subring_sup declaration has sorryAx in its report; it is NOT verified. R74 corrects the two inclusion expressions explicitly. The overall newest core is not certified until the fresh job passes.

## Mathematical additions

R71 proves, for a multiplicative valuation v on a field and v(x)=v(y)=c, the inequality
  v(x^n-y^n) <= c^(n-1) v(x-y)
for positive n (also valid with the natural subtraction convention at n=0), by the geometric-sum factorization and the ultrametric inequality. For nonzero x,y and n>0, if v(x-y)<=c^(n+1), the difference x^(-n)-y^(-n) has valuation at most 1, since its numerator has valuation at most c^(2n) and its denominator has valuation exactly c^(2n). If c<=1 and the closeness bound is c^(k+1), this works simultaneously for every 1<=n<=k. These are actual valuation theorems in the core, not a restatement of the analytic estimate. They implement the inverse-power approximation step of R62. The derivation-stable generated-subring result is the algebraic part of the compositum argument, not yet the full Fuchsian compositum theorem.

## Build repairs

- R70 RR run 49789059580 failed on a scalar-module instance diamond and the namespace of finrank_bot. R73 uses explicit scalar multiplication by a constant Hahn series and the correct root-level theorem. Latest RR and local-algebra runs 49789918995 and 49789918944 were in progress at last check.
- R70 integration run 49789090511 progressed to additional numeric-projection style errors in the LeanPool dependency. R73 retains explicit compatibility edits and changes warningAsError to false in the *local dependency checkout only*. Warnings remain visible; Lean kernel checks and the transitive axiom allowlist are not disabled. Latest full integration run 49790202736 was in progress at last check.
- R74 core correction commit 524880d40b39f9b73615e584d3812926bd2b061f requires a new successful build. Do not interpret the previous failed job as a green overall build.

## Fail-closed release gate

unified/check_final_proof.py requires the actual final proof source unified/MalmquistProof.lean, an exact witness of type MalmquistVD.EremenkoTarget, kernel compilation, and a unique transitive axiom report containing only allowed standard axioms. The required proof source has not yet been constructed. The gate is not a theorem and cannot pass in the current state. Even a future pass will need equivalence of the formal target to the published source statement and independent review.

## Fundamental open dependencies

The exact remaining obligations are R69-verification.md items 1–7: local Laurent embeddings and derivative/order compatibility; complete finite-jet specialization and trace separation; Fuchsian compositum, valuation restriction and finite/scalar descent; coefficient-height and algebroid two-radius estimates on actual analytic functions; final integrated proof. The new valuation and stable-subring lemmas address specific parts, not the remaining global theorem.

Eremenko's original October 5, 2026 note (pp. 3–4) and public problem list were checked again on December 16, 2026. The list still includes the generalization without a solution annotation. The targeted public search did not identify a competing solution. This is not a first-priority certification, particularly without complete historical comparison and independent expert review. No external message or submission was sent.

Release decision: GO for expert review of the labeled classical candidate R65; NO-GO for announcing an established solution or a fully formalized breakthrough. No final theorem exists yet.
