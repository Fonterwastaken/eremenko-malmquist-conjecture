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


end
end MalmquistGeometry

#print axioms MalmquistGeometry.intrinsic_place_dvr
#print axioms MalmquistGeometry.exists_placeLaurentEmbedding

#print axioms MalmquistGeometry.exists_actual_place_rr_jet
