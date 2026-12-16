import CombinedBridges
import MalmquistCorePort

open scoped Polynomial RatFunc
namespace MalmquistGeometry
noncomputable section

variable (k K : Type*) [Field k] [Field K] [Algebra k K]
  [Algebra k[X] K] [Algebra k⟮X⟯ K]
  [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
  [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
  [FunctionField.IsFullConstantField k K] [IsAlgClosed k]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem intrinsic_place_dvr (P : FunctionField.Place k K) :
    IsDiscreteValuationRing P.toValuationSubring := by
  let w := (FunctionField.chartToPlace k K).symm P
  have h : FunctionField.chartToPlace k K w = P :=
    (FunctionField.chartToPlace k K).apply_symm_apply P
  rw [← h, FunctionField.chartToPlace_apply,
    FunctionField.Place.ofChart_toValuationSubring]
  rcases w with v | v
  · change IsDiscreteValuationRing ((v.valuation K).valuationSubring)
    infer_instance
  · change IsDiscreteValuationRing ((v.valuation K).valuationSubring)
    infer_instance

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem exists_placeLaurentEmbedding (P : FunctionField.Place k K) :
    ∃ (t : P.toValuationSubring) (e : K →+* LaurentSeries k),
      Irreducible t ∧
      (∀ c : k, e (algebraMap k K c) = HahnSeries.single 0 c) ∧
      e (t : K) = HahnSeries.single 1 1 ∧
      (∀ x ∈ P.toValuationSubring, ∀ i : ℤ, i < 0 → (e x).coeff i = 0) := by
  letI : IsDiscreteValuationRing P.toValuationSubring := intrinsic_place_dvr k K P
  have hp : Module.finrank k P.residueField = 1 :=
    MalmquistRR.intrinsic_place_degree_one k K P
  letI : FiniteDimensional k P.residueField := FiniteDimensional.of_finrank_pos
    (by rw [hp]; decide)
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible P.toValuationSubring
  let d := MalmquistCore.splitLocalOfDVR k P.toValuationSubring t ht
  have hsep : ∀ a : P.toValuationSubring,
      (∀ n : ℕ, ∃ b : P.toValuationSubring, a = d.t^n * b) → a = 0 :=
    fun a h => MalmquistCore.dvr_separated_by_uniformizer t ht a h
  let e : K →+* LaurentSeries k := d.laurentEmbedding hsep
  refine ⟨t, e, ht, ?_, ?_, ?_⟩
  · intro c
    change d.laurentEmbedding hsep
      (algebraMap P.toValuationSubring K (d.constant c)) = _
    exact d.laurentEmbedding_constant hsep c
  · exact d.laurentEmbedding_uniformizer hsep
  · intro x hx i hi
    change (d.laurentEmbedding hsep
      (algebraMap P.toValuationSubring K ⟨x,hx⟩)).coeff i = 0
    rw [d.laurentEmbedding_on_ring hsep]
    rw [PowerSeries.coeff_coe, if_pos hi]


-- Select one expansion per place, rather than a different one for
-- every jet row. This applies RR to actual constructed expansions.
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem exists_actual_place_rr_jet
    (D : FunctionField.Divisor k K) (rows : ℕ)
    (place : Fin rows → FunctionField.Place k K) (exponent : Fin rows → ℤ)
    (hD : (rows : ℤ) + 1 <
      FunctionField.Divisor.deg k K D + 1 - (FunctionField.genus k K : ℤ)) :
    ∃ (e : FunctionField.Place k K → K →+* LaurentSeries k),
      (∀ P c, e P (algebraMap k K c) = HahnSeries.single 0 c) ∧
      (∀ P, ∃ t : P.toValuationSubring, Irreducible t ∧
        e P (t : K) = HahnSeries.single 1 1) ∧
      (∀ P x, x ∈ P.toValuationSubring →
        ∀ i : ℤ, i < 0 → (e P x).coeff i = 0) ∧
      ∃ f : FunctionField.RRspace k K D, f ≠ 0 ∧
        ∀ i, (e (place i) (f : K)).coeff (exponent i) = 0 := by
  classical
  choose t e ht hc hu hr using fun P : FunctionField.Place k K =>
    exists_placeLaurentEmbedding k K P
  refine ⟨e, hc, fun P => ⟨t P, ht P, hu P⟩, hr, ?_⟩
  exact MalmquistRR.exists_nonzero_rrLaurentJet k K D rows
    (fun i => e (place i)) (fun i => hc (place i)) exponent hD



-- R99. Multiplicative valuation form of the finite-type derivative
-- bound. If a family of integral generators has uniformly bounded
-- derivatives, every element of their generated ring has that bound.
theorem derivative_bound_subring_closure
    {E G : Type*} [Field E] [LinearOrderedCommGroupWithZero G]
    (v : Valuation E G) (D : Derivation ℤ E E) (s : Set E) (C : G)
    (hC : 1 ≤ C) (hreg : ∀ x ∈ s, v x ≤ 1)
    (hder : ∀ x ∈ s, v (D x) ≤ C) :
    ∀ x ∈ Subring.closure s, v x ≤ 1 ∧ v (D x) ≤ C := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact ⟨hreg x hx, hder x hx⟩
  | zero => simp [show 0 ≤ C from zero_le_one.trans hC]
  | one => simp [Derivation.map_one_eq_zero, show 0 ≤ C from zero_le_one.trans hC]
  | add x y hx hy ihx ihy =>
    exact ⟨v.map_add_le ihx.1 ihy.1, by
      rw [map_add]
      exact v.map_add_le ihx.2 ihy.2⟩
  | neg x hx ih =>
    simpa only [map_neg, v.map_neg] using ih
  | mul x y hx hy ihx ihy =>
    constructor
    · rw [v.map_mul]
      calc
        _ ≤ 1 * 1 := mul_le_mul ihx.1 ihy.1 zero_le zero_le
        _ = 1 := one_mul _
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      apply v.map_add_le
      · rw [v.map_mul]
        calc
          _ ≤ 1 * C := mul_le_mul ihx.1 ihy.2 zero_le zero_le
          _ = C := one_mul _
      · rw [v.map_mul]
        calc
          _ ≤ 1 * C := mul_le_mul ihy.1 ihx.2 zero_le zero_le
          _ = C := one_mul _

-- The bound is preserved under localization at units of the valuation.
theorem derivative_bound_div_unit
    {E G : Type*} [Field E] [LinearOrderedCommGroupWithZero G]
    (v : Valuation E G) (D : Derivation ℤ E E) (C : G)
    (a b : E) (ha : v a ≤ 1) (hb : v b = 1)
    (hDa : v (D a) ≤ C) (hDb : v (D b) ≤ C) :
    v (D (a / b)) ≤ C := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    v.map_mul, map_pow, map_inv₀, hb, inv_one, one_pow, one_mul]
  apply v.map_sub_le
  · rw [v.map_mul, hb, one_mul]
    exact hDa
  · rw [v.map_mul]
    calc
      _ ≤ 1 * C := mul_le_mul ha hDb zero_le zero_le
      _ = C := one_mul _


end
end MalmquistGeometry

#print axioms MalmquistGeometry.intrinsic_place_dvr
#print axioms MalmquistGeometry.exists_placeLaurentEmbedding

#print axioms MalmquistGeometry.exists_actual_place_rr_jet

#print axioms MalmquistGeometry.derivative_bound_subring_closure
#print axioms MalmquistGeometry.derivative_bound_div_unit
