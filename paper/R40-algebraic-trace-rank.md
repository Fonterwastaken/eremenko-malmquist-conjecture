# R40 — finite rank of additive relations, an alternative to geometric jet separation

Classical proof supplement (16 December 2026). This is an independent internal derivation of the separation needed in R39, without using a smooth point, a formal two-dimensional slice, or completion of the tuple locus. It does not claim independent external review or complete Lean verification.

## Theorem

Let S be algebraically closed of characteristic zero and E/S a finitely generated field extension. Let C_1,...,C_n be one-variable function fields over S contained in E, with trdeg_S(C_i C_j)=2 for i≠j, and n≥2. The S-vector space

  R = {(f_1,...,f_n) in C_1 × ... × C_n : sum_i f_i in S}

has dimension at most n(n−1).

Consequently, if C/S is a curve function field and the n embeddings C→E have pairwise independent images C_i, the subspace of f∈C for which the sum of its n images belongs to S has dimension at most n(n−1).

## Proof

Choose a nonconstant t_i∈C_i and write ∂_i for the unique S-derivation of C_i with ∂_i t_i=1, obtained from the usual derivation on S(t_i) by finite separable extension.

Let D=Der_S(E,E), an E-vector space. The linear forms L_i(θ)=θ(t_i) on D are nonzero and pairwise linearly independent: a pair t_i,t_j is algebraically independent, can be extended to a transcendence basis of E/S, and the coordinate derivations of its rational function field extend uniquely to E by separability. This also proves that the intersection of the kernels of all θ∈D is S: if a∈E were transcendental over S, use a transcendence basis containing a to get θ(a)=1; the elements algebraic over S already lie in S.

Select δ∈D with δ(t_i)≠0 for all i, and ε∈D such that the ratios λ_i=ε(t_i)/δ(t_i) are distinct. These choices exclude finitely many proper hyperplanes over the infinite field E. For any θ∈D and any x∈C_i,

  θ(x)=θ(t_i) ∂_i(x).

The two E-valued derivations on C_i agree on S(t_i), hence everywhere by separability. No claim is made that θ preserves C_i.

Write m=n−1. For a tuple in R, apply the compositions δ^(m−j) ε^j to its sum, for j=0,...,m. These compositions kill S because m≥1. By the product rule and the displayed restriction identity, the leading derivative term for the i-th summand is

  (δ t_i)^(m−j) (ε t_i)^j ∂_i^m f_i,

and the remaining terms are E-linear combinations of ∂_i^r f_i, 0≤r<m, with coefficients independent of f_i. This follows by induction on the number of applied operators; the leading term arises when the next derivation acts on ∂_i^r f_i, and differentiation of its coefficient only creates lower terms. Commutativity of δ and ε is not needed.

The n equations have Vandermonde coefficient matrix in the n highest derivatives, with entry (δ t_i)^m λ_i^j. Its determinant is nonzero. Thus each ∂_i^m f_i is a fixed E-linear combination of all the lower derivatives.

Define the vector U(f)=(∂_i^r f_i)_{i=1,...,n;0≤r<m} ∈ E^N, N=nm. This map is S-linear and injective (the coordinates with r=0 recover f_i). For every θ∈D the preceding formulas give a matrix A_θ over E, independent of f, with

  θ U(f) = A_θ U(f),

where θ acts componentwise. Indeed for r<m−1 use the restriction formula, and for r=m−1 replace the highest derivative using the inverted Vandermonde system.

Now S-linearly independent solution vectors of this simultaneous system are E-linearly independent. Otherwise choose a minimal E-linear relation among some of them and normalize its first coefficient to 1. Applying any θ and subtracting A_θ times the original relation gives another relation with its first coefficient zero. Minimality implies that every derivative of every coefficient is zero for all θ∈D. The common constant field is S, so the normalized relation was already S-linear, contradiction.

There cannot be more than N E-linearly independent vectors in E^N. This proves dim_S R≤N. Apply the result to the diagonal image of C under the n embeddings for the last assertion. For n=1, the trace-constant subspace is just S.

## Application to the conjecture

In the minimal conjugate-degree step of the main manuscript, pairwise independence of the C_i is already established by finite descent. The R38 local cancellation map on L(kP) has at most floor(k/e) scalar rows, and its kernel dimension tends to infinity. Choose k with

  k+1−g−floor(k/e) > max(1,n(n−1)).

Its kernel cannot be contained in the trace-constant subspace by the theorem. Choose f outside that subspace and set u=sum_i f(p_i). This directly replaces the jet-vanishing constraints in R39, with the same conclusion u∉S. The existing analytic pole cancellation and proximity estimates imply u∈S, a contradiction.

The integral-basis lower bound in R29 again substitutes for Riemann–Roch. Thus the main classical argument can avoid both differential model theory and the auxiliary geometry of a formal two-dimensional slice. The finite-jet proof in R39 is shorter and is retained in the main manuscript, while this alternative gives an algebraic path toward formalization.

## Exact verification boundary

The above proof uses standard separable extension of derivations, finite-dimensional linear algebra, and the Leibniz rule. The simultaneous-system dimension bound and its application to actual derivations in function fields are not yet formalized in Lean. No claim of mathematical priority for this finite-rank result is made.
