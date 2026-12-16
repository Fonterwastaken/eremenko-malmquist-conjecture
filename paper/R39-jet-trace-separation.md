# R39 — trace separation by finite jets; removal of the order-one dichotomy

Classical proof supplement, 16 December 2026. This replaces the model-theoretic independence step of R35/R38. The full conjecture is not yet a Lean theorem and this is not an independent referee report.

## Lemma (pairwise-independent trace separation)

Let S be algebraically closed of characteristic zero, X/S a smooth integral curve, and p_1,...,p_n generic points of X in a field extension of S with trdeg_S S(p_i,p_j)=2 for every i≠j. Assume n≥2. Let Y be the reduced irreducible Zariski closure over S of the tuple in X^n.

There exist points Q_1,...,Q_n in X(S), avoiding any specified finite subset, such that every nonzero rational function f regular at the Q_i and vanishing there to order at least n−1 satisfies sum_i f(p_i) ∉ S.

Proof. Each projection Y→X×X on distinct slots is dominant by pairwise independence. In characteristic zero its differential has rank two on a nonempty open subset of the smooth locus of Y (separability of the function field extension). Likewise each single projection is dominant. Intersect these finitely many nonempty open sets and the inverse images of the complement of the prescribed finite subset. The intersection is nonempty because Y is irreducible. Since S is algebraically closed, select an S-rational point y there. Write Q_i for its projections. At y choose local parameters t_i at Q_i and write α_i=d(t_i∘π_i)|_y. The covectors α_i are nonzero and pairwise linearly independent.

Choose v in T_yY outside the finitely many hyperplanes α_i(v)=0. Choose w outside the finitely many hyperplanes α_i(v)α_j(w)−α_j(v)α_i(w)=0, which are proper because α_i and α_j are independent. This is possible over the infinite field S. Then A_i=α_i(v)≠0 and λ_i=α_i(w)/A_i are pairwise distinct. Choose regular parameters for the smooth local ring at y; its completion is S[[z_1,...,z_t]], t=dim Y. Substituting z_j=v_j U+w_j V defines a continuous S-algebra map to S[[U,V]] under which t_i pulls back to A_i(U+λ_i V) plus terms of degree ≥2. No actual algebraic surface or embedding of the entire function field into S((U,V)) is needed: the substitution is used only on the completed local ring.

Suppose sum_i f(p_i)=a∈S. Since f is regular at every Q_i, this identity holds in O_{Y,y}, and evaluating at y gives a=0. Each f at Q_i has a nonzero leading Taylor coefficient b_i with order d_i≥n−1, since f is nonzero and the local DVR injects into its completion. Let d=min d_i and I={i:d_i=d}. In S[[U,V]], the degree-d part of the relation is sum_{i∈I} b_i A_i^d (U+λ_i V)^d=0. Put s=|I|≤n≤d+1. Comparing the coefficients of U^(d-j)V^j for 0≤j<s and dividing by the nonzero binomial coefficients gives sum_i c_i λ_i^j=0 with c_i=b_i A_i^d. The Vandermonde matrix is invertible because its nodes are distinct. Hence every c_i is zero, a contradiction. QED.

For n=1 the conclusion holds for every nonconstant f by genericity.

## Combine with trace cancellation

Retain the minimal-counterexample reduction, which already proves pairwise independence. At a polar place P choose W with W^e=h and Dh=1, e≥2, as in the main manuscript. Choose the Q_i above avoiding P. Put M=max(1,n−1) (for n=1 choose any Q_1≠P). Let V=L(kP). For k>2g−2, dim V=k+1−g. Impose:
1. a_{-e l}(f)=0 for 1≤l≤floor(k/e), using the Laurent coefficients in W;
2. ord_{Q_i}f≥M for each i, at most nM additional homogeneous linear equations.

The kernel dimension is at least k+1−g−floor(k/e)−nM, which tends to infinity since e≥2. Choose nonzero f therein. It is not constant since it vanishes at Q_1, and its only pole is P. By the lemma (or genericity if n=1), u=sum_i f(p_i)∉S. At any good germ the e polar branches, if present, cancel by the root-of-unity trace calculation; the other summands are regular. The existing proximity and exceptional pole estimates imply T(R_j(c),u)=o(H_j) for every fixed c, hence u∈S. Contradiction.

This is compatible with the elementary integral-basis dimension estimate in R29: dim≥k+d−sum C_Q and pole bound k+C_P, with only floor((k+C_P)/e)+nM conditions. Thus full Riemann–Roch is optional.

## Consequences and limits

The pairwise-to-joint independence upgrade is no longer needed. No DCF_0, nonorthogonality, Manin kernels, or Hrushovski theorem is needed in this revised classical argument. The new lemma is purely algebraic, using smooth local completions, generic rank in characteristic zero and a Vandermonde determinant. It is a substantive reduction, not a fully Lean-certified result.

The remaining formalization requires the actual curve/local-completion geometry, finite-cover Puiseux specialization, algebraic base descent, algebroid height and logarithmic derivative, and assembly into the precise target. The Vandermonde and finite-jet linear-algebra part is amenable to Mathlib. Independent expert review and historical priority checks remain outstanding.
