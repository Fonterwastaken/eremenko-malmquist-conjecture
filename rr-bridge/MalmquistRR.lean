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


-- Rank-nullity on the genuine intrinsic Riemann-Roch space. This
-- gives the cancellation kernel as soon as its actual coefficient
-- map has been constructed; it does not assume the dimension formula.
theorem actual_rr_kernel (D : FunctionField.Divisor k K) (rows : ℕ)
    (hD : (rows : ℤ) + 1 <
      FunctionField.Divisor.deg k K D + 1 - (FunctionField.genus k K : ℤ))
    (L : FunctionField.RRspace k K D →ₗ[k] (Fin rows → k)) :
    1 < Module.finrank k (LinearMap.ker L) := by
  letI : FiniteDimensional k (FunctionField.RRspace k K D) := by
    rw [FunctionField.RRspace_eq_chart]
    infer_instance
  have h := FunctionField.riemann_ineq k K D
  have hdim : rows + 1 < Module.finrank k (FunctionField.RRspace k K D) := by
    change rows + 1 < FunctionField.ell k K D
    omega
  have hr := L.finrank_range_add_finrank_ker
  have hb : Module.finrank k (LinearMap.range L) ≤ rows := by
    simpa [Module.finrank_fin_fun] using (LinearMap.range L).finrank_le
  omega

end
end MalmquistRR

#print axioms FunctionField.riemann_roch
#print axioms FunctionField.riemann_ineq
#print axioms FunctionField.ell_eq_of_deg_ge
#print axioms FunctionField.chartToPlace
#print axioms MalmquistRR.single_place_dimension_lower

#print axioms MalmquistRR.actual_rr_kernel
