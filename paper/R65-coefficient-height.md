# R65 — coefficient height avoids exact normalization

16 December 2026. A simplification of the classical candidate proof. It is not a certified Lean proof.

Let f be a nonzero algebroid function, P_f = X^d + sum_{i<d} a_i X^i its monic minimal polynomial over the meromorphic field k. Use the source's Proposition 1 (Eremenko, October 2026, p. 3): the original K_phi is the algebraic closure of k_phi in K. Define a continuous nondecreasing scale

  C(r,f) = 1 + sum_{i<d} T_m(r,a_i),

where T_m denotes the ordinary projective meromorphic characteristic. For every fixed f, membership in K_phi is equivalent to C(r,f)=O(phi(r)), because phi is eventually bounded below by a positive constant. The forward direction uses relative algebraic closedness of k_phi in k and integrality of minimal coefficients; the reverse direction follows because P_f has coefficients in k_phi. Relative algebraic closedness follows from the ordinary meromorphic root bound (also verified in ProjectVD). The same membership criterion works for sequential smallness when H_j tends to infinity.

## Direct comparison with local-root averages

Let T_N=m+N use the local-root definitions of R45, normalized at the origin too, and r>1. No primitive entire vector or polynomial-variable Jensen/Mahler theorem is needed for the following comparison.

At ordinary z the elementary symmetric coefficient bound is
  log^+|a_i(z)| <= log binom(d,i) + sum_l log^+|f_l(z)|.
The ordinary monic root bound is
  log^+|f_l(z)| <= log 2 + sum_i log^+|a_i(z)|.
For the local Puiseux absolute value v with v(q)<1, the Gauss norm of the split monic polynomial is product_l max(1,v(f_l)); it is also max(1,max_i v(a_i)). Taking logarithms and dividing by log(1/v(q)) yields the exact local pole identity
  sum_l ord_q^-(f_l) = max_i ord_q^-(a_i),
with zeros contributing zero. In particular at every finite base point
  N_a(a_i) <= d p_a(f), and d p_a(f) <= sum_i N_a(a_i).
Here N_a(a_i) is the pole order of the single-valued coefficient, and p_a(f) the normalized local root count. Sum with the nonnegative Jensen weights log(r/|a|) and log r at the origin; obtain
  N(r,a_i) <= d N(r,f), and N(r,f) <= (1/d) sum_i N(r,a_i).
Ordinary T_m(r,a_i) differs from ordinary m+N by O_{a_i}(1). Integrating the two archimedean inequalities and adding the nonarchimedean ones therefore proves
  T_N(r,f) <= C(r,f) + O_f(1),
  C(r,f) <= d^2 T_N(r,f) + O_f(1).
The constants depend only on the fixed function. For r>1 both m and N are nonnegative. These inequalities suffice for every O(H_j) and o(H_j) assertion and for all growth-field constructions. Common-embedding averages still supply the product, sum and root inequalities for T_N; no exact normalization identity is used.

## Good radii and logarithmic growth
If x is transcendental over C(z), one coefficient is a transcendental meromorphic function. Thus C(r,x)/log r tends to infinity by the ordinary rational-function criterion and convexity in log r. If x is algebraic over C(z), C(r,x)=O(log r). Every nonconstant f has at least logarithmic growth since some monic coefficient is nonconstant (otherwise f is algebraic over C). Choose the good radii using the continuous nondecreasing C(r,x), not T_N or the projective characteristic of an entire coefficient vector. Set H_j=C(r_j,x). The already-proved compact maximum argument applies unchanged. Define S using C or equivalently T_N; z belongs to S and x does not. All later bounded-growth comparisons are for fixed functions, so the comparison constants are harmless. For the algebroid logarithmic derivative, R62's direct Poisson–Jensen proof uses only upper bounds on ordinary meromorphic coefficient heights, which are immediate from C.

This removes the formalization dependency on projective entire coefficient-vector normalization, Mahler measure, Jensen in the polynomial variable, and their exact additive error. Ordinary meromorphic characteristic comparison and Jensen/Poisson–Jensen remain dependencies. The Gauss identity is already verified in the R55 ProjectVD run; the local-root averaging and ordinary analytic integrations are not yet fully formalized.

## Source and scope
Eremenko, A generalization of Malmquist's Theorem of 1941, October 5, 2026, Proposition 1 and pp. 3–4, https://www.math.purdue.edu/~eremenko/dvi/malm1.pdf. Source inspected including page images. The comparison is an elementary alternative presentation, not claimed novel as value distribution theory. The direct two-radius estimate in R62 follows the ordinary-meromorphic coefficient method of Valiron (1931), p. 24 and (20), p. 29. No breakthrough certification follows from this reduction.
