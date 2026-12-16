# R31 — elementary characteristic normalization and low-degree case

16 December 2026. Classical auxiliary results; the general conjecture remains an unreviewed candidate and not a fully kernel-checked theorem.

## 1. Normalization without Valiron's Theorem I as a black box

Let f have monic irreducible polynomial over the meromorphic function field k of degree v. Clear denominators and common zeros to obtain entire coefficients A_0,...,A_v without a simultaneous zero (the standard entire-function representation of a meromorphic projective map). Define

T_coeff(r,f) = (avg_{|z|=r} log ||A(z)||_2 - log ||A(0)||_2)/v.

This is continuous and nondecreasing by the circular means of the subharmonic function log ||A||_2. At a fixed z where A_v(z) is nonzero, factor P_z(X)=A_v(z) prod_j (X-f_j(z)). Its Mahler measure M(P_z) equals |A_v(z)| prod_j max(1,|f_j(z)|), by Jensen's formula in the polynomial variable. By the concavity of log and Parseval on the unit circle, M(P_z)<=||A(z)||_2. Conversely every coefficient is bounded by the appropriate binomial coefficient times M(P_z), by elementary symmetric functions. Therefore

log ||A(z)||_2 = log |A_v(z)| + sum_j log^+ |f_j(z)| + O_v(1).

The finitely many exceptional z on any circle cause no difficulty since the logarithmic terms are locally integrable.

At a finite base point z0, write q=z-z0 and extend its additive valuation, normalized by ord(q)=1, to an algebraic closure of the Laurent germ field. The minimum valuation of the A_i is zero because the coefficient vector is primitive at z0. The polynomial Gauss valuation (minimum of the coefficient valuations) is multiplicative: after dividing each factor by a coefficient of minimal valuation, the reductions in the residue polynomial ring are nonzero and have nonzero product. Applying this to the factorization gives

0 = ord_q(A_v) + sum_j min(0,ord_q(f_j)).

Thus the zero order of A_v at z0 equals the sum of normalized pole orders over the v root sheets. For a point on the normalized analytic cover of ramification index e and pole order m in its local uniformizer, the corresponding e sheets have normalized pole order m/e and contribute exactly m in total. Hence N(r,f) is exactly 1/v times the zero counting function of A_v with the standard origin term. Jensen's formula in z gives

avg log |A_v(z)| = N_zeros(r,A_v) + log |leading nonzero Taylor coefficient of A_v at 0|.

Combine with the Mahler measure identity to obtain T_coeff=m+N+O_f(1). This proves the equivalence needed in the candidate proof. It also shows precisely why the degree factor must be included. This is a standard height argument; no novelty claim is made.

For a_i of the monic minimal polynomial, the elementary symmetric expressions give T(r,a_i)<=v T(r,f)+O_f(1) by taking common-cover proximity averages and normalized pole counts. Conversely the monic root estimate (both archimedean and at nonarchimedean valuations) gives T(r,f)<=sum_i T(r,a_i)+O_f(1). These elementary estimates suffice for the construction of the sequential small field.

## 2. A low-conjugate-degree theorem not using model theory

Let B=K_phi and k,K be as in Eremenko's conjecture. Suppose A/B embeds in K and is finitely generated of transcendence degree one, and assume

[k B A : k B] <= 2.

Then the conclusion of the conjecture follows from the candidate's analytic and algebraic-geometric arguments WITHOUT using Hrushovski's dichotomy or any DCF_0 theory.

**Proof.** Construct the sequential small field S containing B as in the main manuscript. The algebraic-growth exceptional case is already handled by finite descent. By algebraic base descent (R28, with R29's affine recovery), if A were a counterexample then SA would be one over S. Let L=kS. Extending the coefficient field from kB to L cannot increase the finite degree, so [L SA:L]<=2. Choose a minimal-conjugate-degree counterexample C/S inside the relative algebraic closure of S(x), with n=[LC:L]<=2. The fixed-field argument in the main proof forces distinct conjugate tuples to be pairwise algebraically independent. With n<=2, pairwise independence is precisely joint independence (for n=1 the tuple is generic over S). Therefore evaluation at the conjugate tuples embeds S(X^n) into K without any model-theoretic theorem.

Now choose a polar point P and a one-pole function f using the integral-basis argument R29. Use the complete local Puiseux orbit and symmetric cancellation (for n<e no negative terms require cancellation). The elementary logarithmic derivative estimate R25 and the exceptional-pole bound yield a nonconstant u in S by its small growth. Joint independence implies u is not in S, a contradiction.

This is an internally derived special-case proof based on the same classical geometric and analytic ingredients, not an independently reviewed or fully formalized result. It should not be labeled novel without comparing the original 1941 theorem and the later literature. The general n>=3 case in the present argument still uses Hrushovski's order-one dichotomy.

## 3. Remaining formal boundaries

R25 removes the general normalization-under-derivation theorem. R28 removes DCF base descent and R29 removes full Riemann–Roch. R31 gives an elementary characteristic normalization. None of these reductions removes the order-one dichotomy from the unrestricted n>=3 argument. Formalizing all remaining algebraic-function specialization and logarithmic derivative estimates in Lean is still substantial work. The separate ProjectVD bridge concerns ordinary single-valued meromorphic functions and the field built from them; it does not prove the multivalued algebroid estimate.
