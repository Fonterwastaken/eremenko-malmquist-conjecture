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
    change ((d.expansion (⟨x,hx⟩ : P.toValuationSubring) : PowerSeries k) : LaurentSeries k).coeff i = 0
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



-- R100: sharpen any finite derivative bound using residue
-- subtraction and the strictly contracting uniformizer. No
-- infinite Laurent-series derivation is used.
theorem derivative_bound_sharpen
    {E G : Type*} [Field E] [LinearOrderedCommGroupWithZero G]
    (v : Valuation E G) (D : Derivation ℤ E E) (t : E) (C : G)
    (ht : v t ≤ 1)
    (hbound : ∀ x ∈ v.valuationSubring, v (D x) ≤ C)
    (hdecomp : ∀ x ∈ v.valuationSubring,
      ∃ c y : E, v (D c) ≤ 1 ∧ y ∈ v.valuationSubring ∧ x = c + t * y)
    (hcontract : ∃ n : ℕ, v t ^ n * C ≤ max 1 (v (D t))) :
    ∀ x ∈ v.valuationSubring, v (D x) ≤ max 1 (v (D t)) := by
  let M := max 1 (v (D t))
  have hM : 1 ≤ M := le_max_left _ _
  have hDt : v (D t) ≤ M := le_max_right _ _
  have hstep (A : G) (hA : ∀ x ∈ v.valuationSubring, v (D x) ≤ A) :
      ∀ x ∈ v.valuationSubring, v (D x) ≤ max M (v t * A) := by
    intro x hx
    obtain ⟨c, y, hc, hy, he⟩ := hdecomp x hx
    have hy' : v y ≤ 1 := hy
    rw [he, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply v.map_add_le
    · exact hc.trans (hM.trans (le_max_left _ _))
    · apply v.map_add_le
      · rw [v.map_mul]
        exact (mul_le_mul_of_nonneg_left (hA y hy) zero_le).trans (le_max_right _ _)
      · rw [v.map_mul]
        have h : v y * v (D t) ≤ 1 * M :=
          mul_le_mul hy' hDt zero_le zero_le
        exact (by simpa only [one_mul] using h : v y * v (D t) ≤ M).trans
          (le_max_left _ _)
  have hi : ∀ n : ℕ, ∀ x ∈ v.valuationSubring,
      v (D x) ≤ max M (v t ^ n * C) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      exact (hbound x hx).trans (by simpa only [pow_zero, one_mul] using
        (le_max_right M C))
    | succ n ih =>
      intro x hx
      refine (hstep _ ih x hx).trans (max_le (le_max_left _ _) ?_)
      by_cases h : M ≤ v t ^ n * C
      · rw [max_eq_right h]
        have he : v t * (v t ^ n * C) = v t ^ (n + 1) * C := by
          rw [pow_succ]
          ac_rfl
        rw [he]
        exact le_max_right _ _
      · rw [max_eq_left (le_of_not_ge h)]
        have hh : v t * M ≤ 1 * M := mul_le_mul_of_nonneg_right ht zero_le
        exact (by simpa only [one_mul] using hh : v t * M ≤ M).trans (le_max_left _ _)
  obtain ⟨n, hn⟩ := hcontract
  intro x hx
  exact (hi n x hx).trans (max_le le_rfl hn)

-- Positive order at a polar point. The unit derivative bound is
-- exactly the conclusion of derivative_bound_sharpen when v(Dt)>1.
theorem polar_order_from_unit_bound
    {E G : Type*} [Field E] [LinearOrderedCommGroupWithZero G]
    (v : Valuation E G) (D : Derivation ℤ E E)
    (t u : E) (m : ℕ) (hm : 0 < m) (ht0 : t ≠ 0)
    (ht : v t < 1) (hDt : 1 < v (D t)) (hu : v u = 1)
    (hDu : v (D u) ≤ v (D t)) (hnat : v (m : E) = 1) :
    v (D (t^m * u)) = v t ^ (m - 1) * v (D t) := by
  have hvt : 0 < v t := v.pos_iff.mpr ht0
  have hDpos : 0 < v (D t) := zero_lt_one.trans hDt
  have hpow : v t ^ m = v t ^ (m - 1) * v t := by
    rw [← pow_succ]
    congr 1
    omega
  have hsmall : v (t^m * D u) < v t ^ (m - 1) * v (D t) := by
    rw [v.map_mul, map_pow]
    calc
      _ ≤ v t ^ m * v (D t) := mul_le_mul_of_nonneg_left hDu zero_le
      _ < v t ^ (m - 1) * v (D t) := by
        rw [hpow, mul_assoc]
        have h := mul_lt_mul_of_pos_right ht hDpos
        simpa only [one_mul] using mul_lt_mul_of_pos_left h (pow_pos hvt _)
  have hlarge :
      v (u * ((m : E) * (t ^ (m - 1) * D t))) =
        v t ^ (m - 1) * v (D t) := by
    simp only [v.map_mul, map_pow, hu, hnat, one_mul]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
  rw [v.map_add_eq_of_lt_right (by rw [hlarge]; exact hsmall), hlarge]



-- R101: a finite local presentation supplies an actual uniform
-- derivative bound. The remaining geometric input is the presentation
-- by finitely many generators and denominators of valuation one.
theorem derivative_bound_of_finite_local_model
    {E G : Type*} [Field E] [LinearOrderedCommGroupWithZero G]
    (v : Valuation E G) (D : Derivation ℤ E E)
    (B : Subfield E) (s : Finset E)
    (hB : ∀ b ∈ B, v b ≤ 1 ∧ v (D b) ≤ 1)
    (hs : ∀ b ∈ s, v b ≤ 1)
    (hrep : ∀ x ∈ v.valuationSubring,
      ∃ a b : E,
        a ∈ Subring.closure ((B : Set E) ∪ (s : Set E)) ∧
        b ∈ Subring.closure ((B : Set E) ∪ (s : Set E)) ∧
        v b = 1 ∧ x = a / b) :
    ∃ C : G, 1 ≤ C ∧ ∀ x ∈ v.valuationSubring, v (D x) ≤ C := by
  classical
  let C := (insert 1 (s.image fun b => v (D b))).sup' (by simp) id
  have hC : 1 ≤ C := Finset.le_sup' id (by simp)
  have hreg : ∀ x ∈ ((B : Set E) ∪ (s : Set E)), v x ≤ 1 := by
    intro x hx
    rcases hx with hx | hx
    · exact (hB x hx).1
    · exact hs x hx
  have hder : ∀ x ∈ ((B : Set E) ∪ (s : Set E)), v (D x) ≤ C := by
    intro x hx
    rcases hx with hx | hx
    · exact (hB x hx).2.trans hC
    · apply Finset.le_sup' id
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have h := derivative_bound_subring_closure v D _ C hC hreg hder
  refine ⟨C, hC, ?_⟩
  intro x hx
  obtain ⟨a, b, ha, hb, hvb, rfl⟩ := hrep x hx
  exact derivative_bound_div_unit v D C a b (h a ha).1 hvb
    (h a ha).2 (h b hb).2



-- R103: pull back an actual place of J to a Fuchsian subfield H,
-- then push its stable local ring into the ambient field E.
-- Its fraction field is H, since every element or its inverse is integral.
theorem fuchsian_local_image
    {B E : Type*} [Field B] [Field E] [Algebra B E]
    (D : Derivation ℤ E E) (H J : IntermediateField B E) (hHJ : H ≤ J)
    (hH : MalmquistVD.IsValuationFuchsian D H)
    (V : ValuationSubring J) (hV : ∀ b : B, algebraMap B J b ∈ V) :
    ∃ R : Subring E, R ≤ V.toSubring.map J.val.toRingHom ∧
      (∀ x ∈ R, D x ∈ R) ∧
      H.toSubfield ≤ Subfield.closure (R : Set E) := by
  let i : H →ₐ[B] J := IntermediateField.inclusion hHJ
  let W := V.comap i.toRingHom
  let R := W.toSubring.map H.val.toRingHom
  have hb : ∀ b : B, algebraMap B H b ∈ W := by
    intro b
    change i (algebraMap B H b) ∈ V
    rw [i.commutes]
    exact hV b
  refine ⟨R, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Subring.mem_map.mp hx
    exact Subring.mem_map.mpr ⟨i a, ha, rfl⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Subring.mem_map.mp hx
    obtain ⟨y, hy, he⟩ := hH W hb a ha
    exact Subring.mem_map.mpr ⟨y, hy, he⟩
  · intro x hx
    let a : H := ⟨x, hx⟩
    rcases W.mem_or_inv_mem a with ha | ha
    · exact Subfield.subset_closure (Subring.mem_map.mpr ⟨a, ha, rfl⟩)
    · have h : x⁻¹ ∈ Subfield.closure (R : Set E) :=
        Subfield.subset_closure (Subring.mem_map.mpr ⟨a⁻¹, ha, rfl⟩)
      simpa only [inv_inv] using (Subfield.closure (R : Set E)).inv_mem h

-- The generated stable ring lies in the actual place and has full
-- compositum as its fraction field. This is the global algebraic
-- half of the polar obstruction argument, with no regularity of J assumed.
theorem stable_ring_generates_fuchsian_compositum
    {B E : Type*} [Field B] [Field E] [Algebra B E]
    (D : Derivation ℤ E E) (H1 H2 : IntermediateField B E)
    (h1 : MalmquistVD.IsValuationFuchsian D H1)
    (h2 : MalmquistVD.IsValuationFuchsian D H2)
    (V : ValuationSubring (H1 ⊔ H2))
    (hV : ∀ b : B, algebraMap B (H1 ⊔ H2) b ∈ V) :
    ∃ R : Subring E,
      R ≤ V.toSubring.map (H1 ⊔ H2).val.toRingHom ∧
      (∀ x ∈ R, D x ∈ R) ∧
      Subfield.closure (R : Set E) = (H1 ⊔ H2).toSubfield := by
  obtain ⟨R1, hR1, hD1, hF1⟩ := fuchsian_local_image D H1
    (H1 ⊔ H2) le_sup_left h1 V hV
  obtain ⟨R2, hR2, hD2, hF2⟩ := fuchsian_local_image D H2
    (H1 ⊔ H2) le_sup_right h2 V hV
  let R := R1 ⊔ R2
  have hR : R ≤ V.toSubring.map (H1 ⊔ H2).val.toRingHom := sup_le hR1 hR2
  refine ⟨R, hR, MalmquistCore.derivation_stable_subring_sup D R1 R2 hD1 hD2, ?_⟩
  have h1' : H1.toSubfield ≤ Subfield.closure (R : Set E) :=
    hF1.trans (Subfield.closure_mono (show (R1 : Set E) ⊆ R from le_sup_left))
  have h2' : H2.toSubfield ≤ Subfield.closure (R : Set E) :=
    hF2.trans (Subfield.closure_mono (show (R2 : Set E) ⊆ R from le_sup_right))
  let J' : IntermediateField B E := (Subfield.closure (R : Set E)).toIntermediateField
    (fun b => h1' (H1.algebraMap_mem b))
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Subring.mem_map.mp (hR hx)
    exact a.property
  · exact (show H1 ⊔ H2 ≤ J' from sup_le h1' h2')


end
end MalmquistGeometry

#print axioms MalmquistGeometry.intrinsic_place_dvr
#print axioms MalmquistGeometry.exists_placeLaurentEmbedding

#print axioms MalmquistGeometry.exists_actual_place_rr_jet

#print axioms MalmquistGeometry.derivative_bound_subring_closure
#print axioms MalmquistGeometry.derivative_bound_div_unit

#print axioms MalmquistGeometry.derivative_bound_sharpen
#print axioms MalmquistGeometry.polar_order_from_unit_bound

#print axioms MalmquistGeometry.derivative_bound_of_finite_local_model

#print axioms MalmquistGeometry.fuchsian_local_image
#print axioms MalmquistGeometry.stable_ring_generates_fuchsian_compositum
