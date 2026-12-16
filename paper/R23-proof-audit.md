# R23: proof audit, dependency boundaries, and source checks

Date: 16 December 2026. This is an internal audit of a candidate proof, not an independent referee report.

## 1. Good radii and small field

The new compact-maximum proof in preprint.tex removes the infinite-iteration presentation. Positivity on [s,infinity) is sufficient; a positive monotone representative of the characteristic may be obtained by a bounded additive shift. The maximum exists by continuity on [s,s+2/T(s)]. The inequality T(r)(b-r)>=2 forces a positive distance to the right endpoint, so division is legitimate. Monotonicity transfers the initial ratio through the original condition on phi, without assuming phi(r+1)=O(phi(r)).

The identity S=acl_K(S intersect k) is a direct consequence of both directions of the monic polynomial characteristic bound. Ordinary meromorphic logarithmic derivative and pole estimates imply stability of S intersect k; differentiation of the minimal polynomial then proves stability of S. This gives a second route to differential closure, without Valiron (21) for multivalued functions. Valiron (20) for algebroid functions is still used for proximity.

## 2. Finite coefficient field and the infinite formal coordinate

The local proof uses infinitely many coefficients of h(t), but it does not require deleting infinitely many bad values. Here is the precise reason.

Choose a finite extension k0/k containing the finitely many small coefficients defining the smooth projective curve, the section P, the etale parameter t, the rational function b=t^(e-1)Dt, and the leading root (e b(0))^(-1/e) of the formal coordinate W. Include the coefficients of F and all the finite algebraic identities needed by the construction. Enlarge k0 if needed to contain the finitely many small coefficients occurring in a primitive presentation of LC/L. Every such k0 is automatically a differential field: the derivative of an element algebraic over k is given by differentiating its minimal polynomial in characteristic zero.

The completion at P of the curve over k0 is k0[[t]]. All b_j in b(t)=sum b_j t^j lie in k0. At an unramified good germ over z0, the formal etale chart identifies the corresponding completion with C[[q,t]], q=z-z0, and all b_j specialize to C[[q]]. The leading coefficient b_0 specializes to a unit. The triangular recursion Dh=1 determines h_j in k0 and, on this germ, in C[[q]]: it uses only addition, multiplication, differentiation and division by nonzero integers and the unit b_0. Thus the infinitely many h_j introduce no new bad values. The formal root W similarly uses only division by integers and its chosen unit leading coefficient. This argument verifies the compatibility of the entire formal series with specialization, not only its finite truncation.

If a tuple specializes to P, the map C[[q,t]] -> C[[q^(1/l)]] given by t=t(q) is continuous because t(q) has positive valuation. Differentiation lowers normalized q-order by at most one, so the chain rule extends by continuity from polynomials. It gives h(q,t(q))=q. The inverse formal coordinate determines the full tuple through the etale chart. Consequently local monodromy is a single complete orbit of e branches through P, not merely a collection of at most e branches.

The cancellation map uses only finitely many negative Laurent coefficients, so its identities commute with specialization. Remaining slots avoid P and are regular even when their Puiseux ramification is nontrivial. Thus no pole of u occurs at any good value.

## 3. Algebraic and model-theoretic checks

The argument for the largest Fuchsian subfield uses composita of stable affine coordinate rings and Seidenberg's integral-closure theorem, which does not require the derivation to kill the coefficient field. Restriction to intermediate fields uses extension and intersection of valuation rings. In finite descent, the Galois action commutes with the derivation by uniqueness of the extension in characteristic zero.

For base descent, use the canonical largest Fuchsian field over a monster differential closure. The reduced fiber relation is invariant under differential automorphisms fixing the base. Its finite-dimensional graded ideal pieces descend because their canonical reduced row echelon matrices have entries in dcl(B)=B. The witness for a nonconstant rational function is a pair of linearly independent sections of a fixed line bundle, not a single section assumed to have prescribed poles. Vanishing of their cross-product on the fiber relation is a finite polynomial system over B. The morphism is finite separable, so equality on generic fibers identifies the subfield. Stable local rings restrict along the places after base change. These are classical proof arguments, not formalized theorems in Lean.

For minimal degree, the classes of conjugate coordinate fields under mutual algebraicity are permuted transitively. Their compositum J for the identity class is finite over C. If C0=J^G_I, then C0 is a differential field, has transcendence degree one, and is finitely generated over S: choose a transcendental t in C0, and use that J is finite over S(t). Its possible Fuchsian subfield would descend from J to C, so C0 remains a counterexample. Since LC0 is contained in the stabilizer's fixed field, its degree is strictly smaller if the class has size greater than one.

The order-one dichotomy is stated explicitly in Rosen, arXiv:math/0510233v2, page 1. Its use depends on the DCF0 algebraic-closure description, stationarity over algebraically closed differential fields, and quantifier elimination on sharp points of a curve. Nonorthogonality to constants gives mutually algebraic nonforking realizations over a common algebraically closed differential field; finite and base descent exclude this case. Geometric triviality then upgrades pairwise algebraic independence to joint independence. No claim is made that these model-theoretic results have been formalized in Lean.

## 4. Verification scope

The R19 run 49739234114 completed successfully; job 153223676925 printed axiom dependencies of all eight then-existing named theorems, all within propext, Classical.choice, Quot.sound. Axiom-audit reported 12 declarations within the allowlist. The R18 PDF job 153223502961 completed successfully and uploaded artifact 16971592265. Both are historical results tied to exact commits, not proof of subsequent changes.

R20–R22 add a genuine real-analysis good-radius theorem, growth-ratio transfer, cyclic coefficient support, a valuation competing-term theorem using Mathlib's Valuation, and differential automorphism/fixed-field stability using Mathlib's Differential.algEquiv_deriv'. Their compilation and axiom status must be checked on the newer run. No theorem in this core is a formal statement of the Eremenko conjecture.

## 5. Priority and source retrieval

On 16 December 2026 Eremenko's public list still links the generalization without a solution annotation: https://www.math.purdue.edu/~eremenko/uns1.html. Targeted searches did not locate a competing proof; this is not proof of priority.

The original 1941 paper is bibliographically confirmed (Acta Math. 74, 175–196, DOI 10.1007/BF02392253). The Tsinghua archive lists it as MathSciDoc 1701.33923 and links https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/5632-11511_2006_Article_BF02392253.pdf. Retrieval failed. DOI, Springer PDF and Project Euclid retrieval attempts also failed. Therefore a full-text comparison of the original method is NOT completed. The current proof relies on Valiron (1931), Seidenberg (1966) and order-one model theory, not on an unverified claim about the details of Malmquist's historical proof.

## 6. Publication decision

Ready for specialist review as an explicitly labeled candidate, not ready to announce a verified solution. Full Lean verification would require formal development or audited imports of the algebroid characteristic and Valiron estimate, curve/valuation geometry and spreading out, and DCF0/order-one dichotomy. An abstract implication with these results as unproved hypotheses is not the full conjecture. No external submission has been made.
