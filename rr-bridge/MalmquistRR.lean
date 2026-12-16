import RiemannRoch.CoordinateFree.RiemannRoch
import Mathlib.RingTheory.LaurentSeries
import Mathlib.FieldTheory.IsAlgClosed.Basic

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


-- R66: Construct the actual finite coefficient map, rather than
-- accepting an arbitrary map on the Riemann-Roch space. Each row
-- selects a Laurent coefficient of an expansion algebra embedding.
-- Constructing the embeddings from intrinsic places is a separate
-- local-geometry obligation.
def rrLaurentJetMap (D : FunctionField.Divisor k K) (rows : ℕ)
    (expansion : Fin rows → K →+* LaurentSeries k)
    (hconstant : ∀ i c, expansion i (algebraMap k K c) = HahnSeries.single 0 c)
    (exponent : Fin rows → ℤ) :
    FunctionField.RRspace k K D →ₗ[k] (Fin rows → k) where
  toFun f i := (expansion i (f : K)).coeff (exponent i)
  map_add' f g := by
    funext i
    change (expansion i ((f : K) + (g : K))).coeff (exponent i) =
      (expansion i (f : K)).coeff (exponent i) +
        (expansion i (g : K)).coeff (exponent i)
    rw [map_add, HahnSeries.coeff_add]
  map_smul' c f := by
    funext i
    change (expansion i (c • (f : K))).coeff (exponent i) =
      c • (expansion i (f : K)).coeff (exponent i)
    rw [Algebra.smul_def, map_mul, hconstant]
    exact HahnSeries.coeff_single_zero_mul

theorem rrLaurentJetMap_kernel (D : FunctionField.Divisor k K) (rows : ℕ)
    (expansion : Fin rows → K →+* LaurentSeries k)
    (hconstant : ∀ i c, expansion i (algebraMap k K c) = HahnSeries.single 0 c)
    (exponent : Fin rows → ℤ)
    (hD : (rows : ℤ) + 1 <
      FunctionField.Divisor.deg k K D + 1 - (FunctionField.genus k K : ℤ)) :
    1 < Module.finrank k (LinearMap.ker (rrLaurentJetMap k K D rows expansion hconstant exponent)) :=
  actual_rr_kernel k K D rows hD _

-- The kernel bound produces an actual nonzero rational function
-- satisfying all the given Laurent/Taylor coefficient constraints.
set_option maxHeartbeats 1000000 in
theorem exists_nonzero_rrLaurentJet (D : FunctionField.Divisor k K) (rows : ℕ)
    (expansion : Fin rows → K →+* LaurentSeries k)
    (hconstant : ∀ i c, expansion i (algebraMap k K c) = HahnSeries.single 0 c)
    (exponent : Fin rows → ℤ)
    (hD : (rows : ℤ) + 1 <
      FunctionField.Divisor.deg k K D + 1 - (FunctionField.genus k K : ℤ)) :
    ∃ f : FunctionField.RRspace k K D, f ≠ 0 ∧
      ∀ i, (expansion i (f : K)).coeff (exponent i) = 0 := by
  let L := rrLaurentJetMap k K D rows expansion hconstant exponent
  letI : FiniteDimensional k (FunctionField.RRspace k K D) := by
    rw [FunctionField.RRspace_eq_chart]
    infer_instance
  have hdim := rrLaurentJetMap_kernel k K D rows expansion hconstant exponent hD
  have hx : ∃ f : LinearMap.ker L, f ≠ 0 := by
    by_contra! h
    have hker : LinearMap.ker L = ⊥ := by
      apply le_antisymm
      · intro x hx
        have hzero := h (⟨x, hx⟩ : LinearMap.ker L)
        have hval : x = 0 := congrArg Subtype.val hzero
        simpa [hval]
      · exact bot_le
    change 1 < Module.finrank k (LinearMap.ker L) at hdim
    rw [hker, finrank_bot] at hdim
    omega
  obtain ⟨f, hf⟩ := hx
  refine ⟨f.val, ?_, ?_⟩
  · intro hz
    exact hf (Subtype.ext hz)
  · intro i
    have h := LinearMap.mem_ker.mp f.property
    exact congrFun h i


-- R69: the intrinsic place really has degree one over an algebraically
-- closed coefficient field. The positive degree follows from the
-- checked coordinate-place residue theorem, not an extra assumption.
set_option maxHeartbeats 1000000 in
theorem intrinsic_place_degree_one [IsAlgClosed k]
    (P : FunctionField.Place k K) : P.degree = 1 := by
  let w := (FunctionField.chartToPlace k K).symm P
  have hp := FunctionField.Chart.placeDegree_pos k K w
  rw [FunctionField.placeDegree_eq] at hp
  have hp' : 0 < P.degree := by simpa [w] using hp
  letI : FiniteDimensional k P.residueField :=
    FiniteDimensional.of_finrank_pos hp'
  let e : k ≃ₐ[k] P.residueField :=
    AlgEquiv.ofBijective (Algebra.ofId k P.residueField)
      IsAlgClosed.algebraMap_bijective_of_isIntegral
  change Module.finrank k P.residueField = 1
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]

theorem single_place_dimension_algClosed [IsAlgClosed k]
    (P : FunctionField.Place k K) (m : ℕ) :
    (FunctionField.ell k K (Finsupp.single P (m : ℤ)) : ℤ) ≥
      (m : ℤ) + 1 - (FunctionField.genus k K : ℤ) :=
  single_place_dimension_lower k K P m (intrinsic_place_degree_one k K P)

end
end MalmquistRR

#print axioms FunctionField.riemann_roch
#print axioms FunctionField.riemann_ineq
#print axioms FunctionField.ell_eq_of_deg_ge
#print axioms FunctionField.chartToPlace
#print axioms MalmquistRR.single_place_dimension_lower

#print axioms MalmquistRR.actual_rr_kernel

#print axioms MalmquistRR.rrLaurentJetMap_kernel
#print axioms MalmquistRR.exists_nonzero_rrLaurentJet

#print axioms MalmquistRR.intrinsic_place_degree_one
#print axioms MalmquistRR.single_place_dimension_algClosed
