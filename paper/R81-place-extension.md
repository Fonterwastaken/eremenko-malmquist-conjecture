# R81 — extending curve places by local expansions

16 December 2026. Classical lemma for the restriction and scalar descent arguments. The formal wrappers R79–R80 are submitted to CI, not a fully checked application to all curve places.

Let B be algebraically closed of characteristic zero, F/B a finitely generated field of transcendence degree one, and V a nontrivial B-valuation ring of F. The smooth complete curve of F identifies V with a discrete valuation ring at a B-point. In particular its residue is B. Choose a uniformizer t. The residue-extraction construction R77 gives an injective homomorphism i:F -> B((t)), fixing B, sending t to the series parameter, and preserving order. Thus V is exactly the inverse image of B[[t]].

## Finite algebraic extension

If G/F is finite, embed B((t)) in its Puiseux algebraic closure P_B. The composite F -> P_B extends to G by algebraic closedness and algebraicity of G/F. Pull back the nonnegative-order ring of P_B along this extended embedding. This is a valuation ring W of G, and W intersect F=V. It contains B and is nontrivial since the image of t has positive valuation. This proves precisely the restriction-of-places step in the Fuchsian restriction lemma, without a separate general valuation-extension theorem.

## Extension of coefficients

Let E/B be any algebraically closed coefficient extension. The natural map E tensor_B F -> E((t)) obtained from the coefficientwise inclusion of B((t)) in E((t)) is injective. To see this, write a nonzero tensor as sum_j e_j tensor f_j with the f_j linearly independent over B. Their Laurent series are B-linearly independent. There is a finite collection of coefficient indices for which the matrix of their coefficients has column rank equal to the number of f_j: otherwise the span of all coefficient rows would be a proper subspace of B^n, giving a nonzero linear combination whose every coefficient vanishes. The same full-rank minor remains nonzero over E, so an E-linear combination of these series can vanish only if every e_j is zero. This proves injectivity.

Passing to fractions embeds E(F) in E((t)), fixing E. Pulling back E[[t]] yields a nontrivial E-place of E(F) restricting to V. If a further finite extension J/E(F) is involved, apply the preceding algebraic-extension argument over E. This supplies the extension of a B-place to the scalar-extended field and then to J required in R51.

The argument does not prove that Fuchsian regularity persists under scalar extension (that uses stable affine rings), nor the existence of the maximal Fuchsian field. It replaces only the place extension parts of the descent. It also still uses the identification of every nontrivial B-valuation ring of a one-variable function field with a curve place, and the valuation compatibility of the constructed Laurent expansion.

## Lean implementation boundary

R79 constructs the constant, uniformizer, and residue-unit order lemmas for the actual Laurent homomorphism. R80 adds an extension of a ring embedding into Puiseux over arbitrary algebraically closed characteristic-zero coefficient fields using IsAlgClosed.lift. It defines the valuation ring as a pullback of the genuine Hahn additive valuation and proves the restriction of the extended place using ValuationSubring.comap_comap. The full scalar-extension tensor injection and the exact application to all intrinsic places have not been formalized. These new declarations must be verified by their own CI and cannot be counted as verified merely because the upstream Newton-Puiseux theorem is checked.
