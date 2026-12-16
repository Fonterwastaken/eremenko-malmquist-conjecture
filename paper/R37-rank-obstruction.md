# R37 — a rank obstruction before applying the order-one dichotomy

Classical candidate supplement, not an independently reviewed or Lean-certified theorem.

Retain the minimal-counterexample construction, the finite conjugate tuple set of size n, a polar place P of order parameter e >= 2, the one-pole function f of pole order m, and the good-germ and growth estimates of the R35 manuscript. Do not yet apply Hrushovski's dichotomy.

Put t = trdeg_S S(p_1,...,p_n). Since each tuple has transcendence degree one, there is a subset I of t tuples which is jointly algebraically independent over S (choose a transcendence basis from one nonconstant function on each curve factor; the corresponding coordinate fields are algebraic over these functions). In particular the f-values in those t slots are algebraically independent.

**Claim.** If e > n, or if e <= n and t + e >= n + 2, the R35 cancellation and growth estimates give a contradiction without the dichotomy.

Proof. If e > n, the good-germ lemma says no tuple can hit P, so one nonconstant f-value suffices. Otherwise every full polar cycle has exactly e distinct slots among n. Its intersection with I has at least t+e-n >= 2 slots. At a good germ, either all selected slots are regular, or the polar selected slots form some subset of size ell >= 2, with distinct phases among the e roots of unity. There are finitely many possible selected subsets and phase assignments. Impose cancellation for every such pattern in the polynomial space on t variables of individual degree at most k, of dimension d^t, d=k+1. For a fixed pattern the negative Laurent powers start no lower than -ell*m*k; their coefficient polynomials involve the remaining t-ell variables and have individual degree <= k. Thus at most ell*m*k*d^(t-ell) scalar conditions occur. Since ell >= 2, this is at most ell*m*d^(t-1). The total over all patterns is <= C*d^(t-1) for a constant C independent of k. For d >= C+2, the simultaneous kernel has dimension >1. A nonconstant element evaluates to a function u outside S by independence; at every good germ it has no poles by construction. The R35 proximity and exceptional pole estimates apply verbatim to this finite polynomial combination and force u in S. Contradiction.

Consequently, a minimal counterexample before the dichotomy would have to satisfy, at every polar place,

    2 <= e <= n,    t <= n-e+1.

For n>=2, minimality gives pairwise independence and therefore t>=2. In particular e=n is excluded independently of the model-theoretic theorem. For n<=2 the existing low-degree argument applies. The rank obstruction does not remove the need for the dichotomy in general: pairwise independence alone does not force t=n (for example x,y,x+y). It is not a new unconditional proof of the conjecture. The argument still depends on the classical analytic and descent steps of the manuscript and needs review.
