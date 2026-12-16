import RiemannRoch.CoordinateFree.RiemannRoch

/-!
R47: independent pinned Riemann–Roch bridge using Guanghao Li's intrinsic
valuation-subring places and divisor spaces (Apache-2.0).
The theorem below uses the genuine RR space of a single-place divisor.
The separate degree-one hypothesis must be discharged at algebraically
closed bases by the residue-field theorem in the final integration.
-/
open scoped Polynomial RatFunc

namespace MalmquistRR

noncomputable section

variable (k K : Type*) [Field k] [Field K] [Algebra k K]
  [Algebra k[X] K] [Algebra k⟮X⟯ K]
  [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
  [FunctionField.IsFullConstantField k K]

theorem single_place_dimension_lower
    (P : FunctionField.Place k K) (m : ℕ) (hP : P.degree = 1) :
    (FunctionField.ell k K (Finsupp.single P (m : ℤ)) : ℤ) ≥
      (m : ℤ) + 1 - (FunctionField.genus k K : ℤ) := by
  classical
  have h := FunctionField.riemann_ineq k K (Finsupp.single P (m : ℤ))
  simpa [FunctionField.Divisor.deg_formula, Finsupp.sum_single_index, hP] using h

end
end MalmquistRR

#print axioms FunctionField.riemann_roch
#print axioms FunctionField.riemann_ineq
#print axioms FunctionField.ell_eq_of_deg_ge
#print axioms FunctionField.chartToPlace
#print axioms MalmquistRR.single_place_dimension_lower
