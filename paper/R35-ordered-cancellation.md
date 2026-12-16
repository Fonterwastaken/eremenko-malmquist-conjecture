# R35 — cancellation without symmetric powers

16 December 2026. A simplification of the candidate classical argument, not an independent referee report.

The previous proof constructs a symmetric F to ensure u=F(p_1,...,p_n) is in L=kS. This extra property is unnecessary. The contradiction only uses u in K, u outside S by joint independence, and T(R_j(c),u)=o(H_j) for each c. Therefore one may use the full polynomial tensor space and impose conditions for all possible orderings of the polar cycle.

## Lemma (ordered-cycle cancellation)

Let S be algebraically closed of characteristic zero, X/S a smooth projective curve, P a point, f a rational function with its only pole at P of order m>=1, W a formal uniformizer at P, and e>=2 an integer. Let p_1,...,p_n be jointly independent generic points over S. Suppose that at every good analytic germ the indices of tuples hitting P are either empty or form a full e-cycle with W_i=ζ^j s for j=0,...,e-1, s^e=q. Here ζ is a primitive e-th root in S.

Put d=k+1 and let V be span(1,f,...,f^k). The monomials in n independent variables with individual degree <=k have dimension d^n. Under evaluation on X^n they are independent because f defines a dominant map X->P^1 and the product map is dominant. For each ordered injection iota:{0,...,e-1}->{1,...,n}, substitute W_(iota(j))=ζ^j s, leaving the other n-e slots as independent variables. The expansion begins at s^(-emk). Each negative Laurent coefficient is a polynomial of individual degree at most k in the remaining f-values, so its vanishing gives at most d^(n-e) linear equations over S.

There are J=n(n-1)...(n-e+1) ordered injections. All cancellations together impose at most J e m k d^(n-e) scalar linear conditions. If n>=e, choose d>=J e m+2 and k=d-1. Then

dim ker >= d^n - J e m k d^(n-e)
        >= d^n - J e m d^(n-1)
        >= 2 d^(n-1)>1.

Thus the simultaneous kernel contains a nonconstant polynomial F. If n<e there are no conditions and any nonconstant polynomial works. For every good analytic germ the full cycle is covered by one ordered injection, including any choice of s and ζ-ordering; replacing s by another e-th root just permutes the ordering. The identities cancel all negative powers before the other, regular slots are substituted. Therefore u has no poles above ordinary values.

There is no claim that u is fixed by Gal(N/L): it need not be. It is an element of K because all p_i and all coefficients of F belong to K. The characteristic and exceptional pole estimates are valid for any finite sum of products on a common cover, so symmetry is not needed in those estimates either. Joint independence still gives u outside S. The same final contradiction follows.

## What was removed

* dimension and realization of Sym^n V;
* the proof that a cyclically invariant expansion has support in eZ;
* the requirement that the selected nonconstant F be Galois invariant.

The number of constraints has a larger finite constant J e m, but the power of d remains <=n-1. There is no quantitative degree constraint in the conjecture. This is a more economical route to eventual formalization, not a proof of joint independence or a formalization of the Puiseux specialization.

## Related work

T. Kecker, *On the singularity structure of differential equations in the complex plane*, PhD dissertation, UCL, 2014, §5.1, Theorem 5.4 (rational first-order equations with admissible algebroid solutions) and p. 60, Theorems 5.5–5.6, https://discovery.ucl.ac.uk/id/eprint/1458551/2/PhDthesisTK_final.pdf. Kecker explicitly identifies extending the general 1941 theorem to admissible solutions as future work. His rational-case argument uses symmetric branch combinations and Nevanlinna estimates. The present candidate uses a simultaneous linear cancellation on arbitrary curves and a model-theoretic independence reduction; do not claim priority for the general use of symmetric functions or small-growth estimates. Eremenko's 2021 and October 2026 notes corroborate the historical distinction. The 1941 archive download is still inaccessible, and a complete priority search and independent review remain outstanding.
