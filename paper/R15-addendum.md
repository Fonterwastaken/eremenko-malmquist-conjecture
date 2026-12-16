# R15: a smaller cancellation space (candidate simplification)

Choose one nonconstant f in L(mP) by Riemann–Roch, with its only pole at P and pole order m. For an integer k≥1, use V=span_S(1,f,...,f^k), a space of dimension k+1, in place of all of L(kP). On X^n its tensor products are linearly independent because f in each factor gives a dominant finite map X^n→(P^1)^n. The symmetric tensor subspace has dimension binom(k+n,n).

When e≤n, substitute W_i=ζ^(i-1)s for the e coordinates meeting P. The expansion begins at s^(-emk). By symmetry under cyclic permutation of the e slots, it is invariant under s↦ζs. Thus only powers divisible by e occur. There are at most mk negative powers to eliminate. Each coefficient lives in the tensor product of n-e copies of V and gives at most (k+1)^(n-e) linear equations.

The kernel therefore has dimension at least binom(k+n,n) - mk(k+1)^(n-e). This exceeds one for all sufficiently large k because e≥2. In particular put d=k+1 and choose d≥n!(m+2); then the kernel dimension is at least d^n/n! - m d^(n-1) ≥ 2d^(n-1)>1. For n<e no cancellation conditions are needed.

The proximity and exceptional pole estimates reduce to the single function f using T(f^j)=j T(f)+O(1) and the monic integral relation over S[Df/f] established in the main manuscript. This simplifies the candidate argument but does not independently verify the analytic specialization, descent, or model-theoretic steps.

## Normalization clarification

Eremenko's displayed coefficient-vector characteristic of an algebroid function of fixed degree can differ from the branch-averaged characteristic by a fixed multiplicative degree factor; the normalization at the origin must likewise be consistent. Membership in K_phi and membership in the sequential small field are unchanged by fixed positive degree factors and bounded errors. Use the branch-averaged m+N normalization throughout the proof and a continuous nondecreasing representative for the good-radius selection. The finite-cover pole count must use ramification weights when converting normalized valuations to orders in a local uniformizer.
