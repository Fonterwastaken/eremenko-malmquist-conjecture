# R29 — remove Riemann–Roch from the candidate proof

16 December 2026. Classical auxiliary argument. Not a complete Lean formalization.

## 1. The single-pole lemma by integral bases

Let B be algebraically closed of characteristic zero and F/B a finitely generated one-variable function field. For any place P of F/B, there exists a nonconstant f in F with no poles outside P.

**Proof.** Choose a uniformizer t at P and let z=1/t. Then F/B(z) is a finite separable extension of degree d, and P is one of the places Q above infinity. Write e_Q=-ord_Q(z)>0 for their ramification indices. Since the residue fields of these B-places are B, the fundamental equality for the finite extension gives sum_Q e_Q=d. Equivalently, the finite morphism defined by z on the smooth projective curve has degree d, and its fiber over infinity has multiplicities e_Q.

Let R be the integral closure of B[z] in F. It is finite free of rank d as a B[z]-module. Here no general curve Riemann–Roch result is required: choose a B(z)-basis b_i of F consisting of integral elements, by clearing denominators in the minimal polynomials. By separability the trace pairing is nondegenerate, with trace-dual basis c_i. If x is integral over B[z], then Tr(x b_i) belongs to B[z] (it is integral over B[z], lies in B(z), and B[z] is integrally closed). Consequently R is contained in the finite free module sum B[z] c_i and contains sum B[z] b_i. Since B[z] is a Noetherian PID, R is a finite torsion-free and hence free module of rank d.

Choose an integral basis u_1,...,u_d of R. Every u_i is regular at every Q where z is regular: it satisfies a monic polynomial over B[z] and the local valuation ring is integrally closed. For each Q over infinity put C_Q=max(0,max_i(-ord_Q(u_i))). For integer k>=0 consider the B-vector space

V_k = span_B { z^j u_i : 0<=j<=k, 1<=i<=d }.

The basis over B[z] implies dim V_k=d(k+1). Each element has no poles except possibly over infinity, and at a place Q above infinity its pole order is at most k e_Q+C_Q. Requiring all negative Laurent coefficients at Q to vanish gives at most k e_Q+C_Q homogeneous B-linear conditions (the residue field is B and the completion is B((t_Q))). Thus the subspace of V_k regular at every Q above infinity other than P has dimension at least

d(k+1)-sum_{Q != P}(k e_Q+C_Q)
= e_P k+d-sum_{Q != P}C_Q.

This tends to infinity. For sufficiently large k it exceeds one, so there is a function f in the subspace outside the one-dimensional space of constants. It has no poles outside P. A nonconstant rational function on a projective integral curve has some pole (it defines a finite surjective morphism to P^1), so P is indeed its unique pole. QED.

The construction uses finite field extensions, a trace pairing, PID module theory, discrete places, and rank-nullity. These are closer to existing formal libraries than Riemann–Roch for arbitrary smooth projective curves.

## 2. Base descent needs no Riemann–Roch either

In R28, step 5, replace the fixed line-bundle construction by the following affine argument.

Choose any nonempty affine open U of X defined over B. For Omega/B, every member h of Omega(X) is a ratio a/b of elements of Omega[U]. The numerator and denominator lie in V tensor_B Omega for a finite-dimensional B-subspace V of B[U] (expand both as finite sums of elementary tensors). If h is in the maximal Fuchsian field over Omega, the cross-product a tensor b-b tensor a vanishes on the reduced relation restricted to U times U.

To justify the last assertion, all irreducible components of the fiber relation dominate each factor: a finite morphism of smooth integral curves is flat (its finite local modules over DVRs are torsion-free and free), so its pullback along itself is finite flat over either factor. A nonzero function on the base is a nonzerodivisor in a finite flat algebra and lies in no minimal prime. The same minimal primes survive reduction. Thus the generic equality of the two ratios gives cross-product equality on the entire reduced relation. Alternatively define the relation as the closure of the reduced generic fiber relation, with only dominating components.

The relation descends to B by R28. Its restriction to U times U is affine and the map V tensor_B V -> B[R_B intersect U^2] has finite-dimensional image. Vanishing of the cross-product is therefore finitely many polynomial equations over B in the coefficients of a,b. Nonproportionality is a nonvanishing minor; choose the witness minor and adjoin an inverse variable. The algebraic system has a solution over Omega, hence over algebraically closed B. The resulting ratio is nonconstant and belongs to the maximal field by generic separability.

Consequently neither R28 base descent nor the cancellation argument needs the full Riemann–Roch theorem. The geometric inputs still include the function-field/curve correspondence, finite morphisms and their degree, the local DVR completions, and finite coefficient spreading out. This is a dependency reduction, not a claim that those remaining geometric statements are formalized.
