# R45 — local-root formulation of algebroid value distribution

Classical dependency reduction for the R40 candidate, 16 December 2026. This is not a full Lean proof or an independent referee report.

The proof can avoid constructing global finite branched analytic covers. Only local algebraic closures of Laurent germ fields, ordinary complex estimates on simple roots, and meromorphic coefficient characteristics are required. Newton–Puiseux and smooth curve local geometry are still needed.

## 1. Normalized counts from local roots

Let k be the meromorphic field on C, K its algebraic closure, and f in K of degree d over k. At each a in C put q=z-a and embed k in C((q)) by Laurent expansion. Choose the algebraic closure of this Laurent field equipped with the normalized extension of the q-adic valuation. By Newton–Puiseux its elements belong to finite Puiseux extensions C((q^(1/l))); valuation is rational with ord(q)=1. Define

p_a(f) = (1/d) sum over the d roots x of the monic minimal polynomial of f of max(0,-ord_q(x)).

The roots are distinct in characteristic zero (the element zero contributes zero). Define N(r,f) by summing p_a(f) log(r/|a|) over 0<|a|<=r and adding p_0(f) log r. Only finitely many nonzero terms occur in any compact disk: at a point where all monic coefficients are holomorphic, all roots are integral in the valuation ring and have no pole.

For proximity, at points z where the meromorphic coefficients and discriminant are ordinary, take the d distinct numerical roots x_i(z) and average the sum of log^+|x_i(z)| over the circle, divided by d. Local holomorphic roots exist away from the discrete exceptional set. The sum is independent of ordering and integrable: the monic root bound dominates it by a constant and a finite sum of log^+ of meromorphic coefficients, with at worst logarithmic singularities on the circle. Values at the finitely many excluded points on the circle are immaterial.

For a primitive entire coefficient vector A=(A_0,...,A_d), the Gauss valuation identity at a gives ord_q A_d = sum of the negative root orders (with signs changed). Indeed the minimum of the valuations of A_i is zero, Gauss valuation is additive on polynomial products, and the linear factor X-x has Gauss valuation min(0,ord x). Thus p_a(f)=ord_q A_d/d. At ordinary z, Mahler's measure identity and comparison with Euclidean coefficient norm give log||A|| = log|A_d| + sum_i log^+|x_i(z)| + O_d(1). The ordinary meromorphic Jensen formula applied to A_d, with the origin term, gives

T_N(r,f)=m(r,f)+N(r,f)=T_projective(r,A)/d+O_f(1).

This is the R31 normalization proof in local language. It does not require the existence of a globally normalized analytic cover. The normalization is equivalent for growth conditions to Eremenko's coefficient characteristic (which has no degree factor). It also explains the normalized origin term. No reliance on a possible typographical degree-factor inconsistency in the source is necessary.

## 2. Simultaneous estimates by embeddings, not global sheets

For a finite extension E/k containing a finite collection of algebroid functions, each embedding of k(f) in the local algebraic closure extends to exactly [E:k(f)] embeddings of E. Hence p_a(f) can equally be computed as the average of max(0,-ord_q sigma(f)) over the [E:k] embeddings sigma of E into the local algebraic closure. The same multiplicity assertion holds for numerical branches at all ordinary z of a primitive presentation of E/k: after deleting its coefficient/discriminant zeros and poles and the poles in rational expressions for the chosen elements, simple holomorphic root germs represent all embeddings. The deletion for this numerical comparison is used only up to measure zero in the circle integrals; it is NOT used as the exceptional set in the pole-counting argument.

This observation gives the usual product and sum inequalities for both m and N by pointwise root/valuation inequalities and finite averaging. It also gives both directions of the monic coefficient comparison. It is the local substitute for the common-cover language in earlier versions.

## 3. Exceptional base values controlled by meromorphic small coefficients

Let A be the finite list of nonzero elements of S needed for the curve model, polar section, local parameter, rational functions, inverted denominators, finite Laurent cancellation jets and the primitive tuple presentation. For each a in A include the nonzero coefficients of the monic minimal polynomial of a and of 1/a over k, and their nonzero discriminants, in a finite meromorphic list B0. All are in S intersect k by the monic coefficient bounds, Galois invariance and field closure.

Delete the zeros and poles of the elements of B0. The reduced integrated counting function of the resulting set E0 is o(H_j) at each R_j(c), by the ordinary first main theorem and the finite union bound. At each remaining base point, every image of a in the local Puiseux field is a nonvanishing holomorphic germ: the monic polynomial has holomorphic coefficients, all roots are simple, and the reciprocal polynomial makes the roots units. The holomorphic implicit function theorem gives the simple holomorphic germs; equivalently the roots lift by the formal Hensel lemma and have q-order zero.

Consequently any embedding of the finite field generated by A into the local algebraic closure has image in C((q)), with all listed generators and denominators regular units. Compatibility of the algebraic derivations with local Laurent expansion follows from uniqueness of their separable extension from k.

The tuple presentation can still involve arbitrary, large meromorphic functions. Do not delete their poles or discriminant zeros. They remain elements of C((q)) at every base point, and the distinct roots of the primitive polynomial are distinct in the algebraic closure of that field even if their numerical values specialize together. All local monodromy arguments occur in this algebraic closure, not in the numerical root set at the special point.

## 4. Local cancellation for every embedding

Take a finite extension E/k containing all conjugate tuple coordinates, all small coefficients needed above and the trace u. For any base point outside E0 and any embedding E into the local Puiseux closure extending the Laurent expansion of k, the small coefficient field maps into C((q)), with the prescribed units.

Over this coefficient germ the proper model of the curve and the formal coordinate W are available as in the main manuscript. The finite set of distinct conjugate tuples is stable under local Puiseux automorphisms fixing C((q)): use a primitive polynomial and rational coordinate formulas over the finite coefficient field, with degree equal to n by irreducibility over the larger field kS. Each tuple specializes by properness. The identity W^e=q holds for any tuple through P, by formal differentiation. Such tuples, if present, therefore make a complete e-cycle. The negative multiple-of-e coefficients of f vanish identically, hence also in each good coefficient germ. The cyclic trace has no negative powers. Every other slot is regular. It follows that ord_q sigma(u)>=0 for every embedding sigma, not just for a selected germ. Thus p_a(u)=0 for a outside E0.

At exceptional a apply the monic integral equation for f over S[Df/f] separately under every embedding. If f has a pole of order lambda>0 in normalized q-valuation, its log derivative has order -1 (differentiate its Puiseux leading monomial in characteristic zero). The competing monic term yields

lambda <= C + sum_alpha C ord_q^-(sigma(a_alpha)).

For a sum take the maximum bound, or use the sum over its finitely many slots. Average over embeddings and sum the resulting normalized local pole orders with their Jensen weights. The constant term contributes O(Nbar_E0), not a count of all points. The small coefficients contribute O(sum T(r,a_alpha)), and origin weights are normalized as in section 1. This proves N(R_j(c),u)=o(H_j) without any global branched-cover construction.

The proximity argument uses the same numerical root averages and the local two-radius estimate in the main manuscript. Therefore the growth contradiction is unchanged.

## 5. Formalization boundary

The remaining analytic obligations in this formulation are local Newton–Puiseux (or a suitable algebraic closure of complete discretely valued fields with tame cyclic inertia), ordinary Jensen/Poisson–Jensen and harmonic derivative estimates, and the root-average characteristic bounds. Global analytic Riemann-surface construction and common-cover compatibility are no longer dependencies. The R43–R44 Lean coefficient characterization identifies the growth field algebraically, but does not yet formally prove its equivalence with this local-root characteristic. The R42 trace theorem acts on genuine Laurent series and R44 constructs the triangular primitive coefficients, but neither establishes their specialization on an actual curve. CI and independent review remain required.
