import VD.AlgebraicDependence.GrowthField
import VD.LLD.LogDerivTwoRadius
import VD.SMT.ProximityEstimates
import VD.MathlibSubmitted.DivisorDeriv
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
Bridge to ProjectVD, pinned independently of the older Lean core.
This constructs the actual sequential meromorphic growth field, not a
surrogate field with assumed closure. It does NOT prove the algebroid
logarithmic derivative estimate or the Eremenko conjecture.
-/

open Asymptotics Filter Set
namespace MalmquistVD

noncomputable section

abbrev MerField := MeromorphicOn.functionRing ℂ ℂ Set.univ

def SeqSmall (R : ℝ → ℕ → ℝ) (H : ℕ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ c ∈ Set.Ico (0 : ℝ) 1, (fun j => u (R c j)) =o[atTop] H

theorem seqSmall_isGrowthClass (R : ℝ → ℕ → ℝ) (H : ℕ → ℝ)
    (hR : ∀ c ∈ Set.Ico (0 : ℝ) 1, Tendsto (R c) atTop atTop)
    (hH : Tendsto H atTop atTop) :
    IsGrowthClass atTop (SeqSmall R H) where
  le_atTop := le_rfl
  const x := by
    intro c hc
    refine isLittleO_const_left.2 (Or.inr ?_)
    simpa [Function.comp_def, Real.norm_eq_abs] using tendsto_abs_atTop_atTop.comp hH
  add hu hv := by
    intro c hc
    exact (hu c hc).add (hv c hc)
  of_le {u v} hv hu huv := by
    intro c hc
    have hu' := (hR c hc).eventually hu
    have huv' := (hR c hc).eventually huv
    have hbig : (fun j => u (R c j)) =O[atTop] (fun j => v (R c j)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [hu', huv'] with j hj hle
      rw [one_mul, Real.norm_of_nonneg hj]
      exact hle.trans (le_abs_self _)
    exact hbig.trans_isLittleO (hv c hc)

noncomputable def sequentialMeromorphicField (R : ℝ → ℕ → ℝ) (H : ℕ → ℝ)
    (hR : ∀ c ∈ Set.Ico (0 : ℝ) 1, Tendsto (R c) atTop atTop)
    (hH : Tendsto H atTop atTop) : IntermediateField ℂ MerField :=
  MeromorphicOn.FunctionRing.growthField (seqSmall_isGrowthClass R H hR hH)

theorem mem_sequentialMeromorphicField_iff (R : ℝ → ℕ → ℝ) (H : ℕ → ℝ)
    (hR : ∀ c ∈ Set.Ico (0 : ℝ) 1, Tendsto (R c) atTop atTop)
    (hH : Tendsto H atTop atTop) (a : MerField) :
    a ∈ sequentialMeromorphicField R H hR hH ↔
      SeqSmall R H (MeromorphicOn.FunctionRing.characteristic a) :=
  Iff.rfl

theorem sequentialMeromorphicField_relatively_closed
    (R : ℝ → ℕ → ℝ) (H : ℕ → ℝ)
    (hR : ∀ c ∈ Set.Ico (0 : ℝ) 1, Tendsto (R c) atTop atTop)
    (hH : Tendsto H atTop atTop) (a : MerField)
    (ha : IsAlgebraic (sequentialMeromorphicField R H hR hH) a) :
    a ∈ sequentialMeromorphicField R H hR hH :=
  MeromorphicOn.FunctionRing.mem_growthField_of_isAlgebraic
    (seqSmall_isGrowthClass R H hR hH) ha


-- The algebroid ambient field and the relative algebraic closure of S0.
-- This gives actual field types, not axioms about a symbolic predicate.
abbrev AlgebroidField := AlgebraicClosure MerField

-- Fix the canonical integer scalar structures before elaborating
-- the concrete derivation types; avoid competing inherited algebras.
local instance (priority := 2000) merFieldIntAlgebra : Algebra ℤ MerField :=
  Ring.toIntAlgebra MerField
local instance (priority := 2000) algebroidIntAlgebra : Algebra ℤ AlgebroidField :=
  Ring.toIntAlgebra AlgebroidField

noncomputable def sequentialAlgebroidField (R : ℝ → ℕ → ℝ) (H : ℕ → ℝ)
    (hR : ∀ c ∈ Set.Ico (0 : ℝ) 1, Tendsto (R c) atTop atTop)
    (hH : Tendsto H atTop atTop) :
    IntermediateField (sequentialMeromorphicField R H hR hH) AlgebroidField :=
  algebraicClosure _ _

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem sequentialAlgebroidField_isAlgClosure (R : ℝ → ℕ → ℝ) (H : ℕ → ℝ)
    (hR : ∀ c ∈ Set.Ico (0 : ℝ) 1, Tendsto (R c) atTop atTop)
    (hH : Tendsto H atTop atTop) :
    IsAlgClosure (sequentialMeromorphicField R H hR hH)
      (sequentialAlgebroidField R H hR hH) := by
  unfold sequentialAlgebroidField
  infer_instance


/- R36: formal statement on the actual meromorphic/algebroid ambient
   field. This is a definition of a proposition, NOT a proof.
   The valuation-ring formulation is intended to agree with the
   local-ring formulation for one-variable function fields; that
   equivalence has not yet been formalized. -/

def AdmissiblePhi (phi : ℝ → ℝ) : Prop :=
  Continuous phi ∧ Monotone phi ∧ (∀ r ≥ 0, 0 < phi r) ∧
    (fun r => phi (r + 1 / phi r)) =O[atTop] phi

noncomputable def phiMeromorphicField (phi : ℝ → ℝ)
    (hphi : (1 : ℝ → ℝ) =O[atTop] phi) :
    IntermediateField ℂ MerField :=
  MeromorphicOn.FunctionRing.growthField (isGrowthClass_isBigO le_rfl hphi)

noncomputable def phiAlgebroidField (phi : ℝ → ℝ)
    (hphi : (1 : ℝ → ℝ) =O[atTop] phi) :
    IntermediateField (phiMeromorphicField phi hphi) AlgebroidField :=
  algebraicClosure _ _

def ExtendsMeromorphicDeriv (D : Derivation ℤ AlgebroidField AlgebroidField) : Prop :=
  ∀ (f : ℂ → ℂ) (hf : Meromorphic f) (hdf : Meromorphic (deriv f)),
    D (algebraMap MerField AlgebroidField hf.toFunctionRing) =
      algebraMap MerField AlgebroidField hdf.toFunctionRing

def IsDifferentialSubfield {B E : Type*} [Field B] [Field E] [Algebra B E]
    (D : E → E) (A : IntermediateField B E) : Prop :=
  ∀ x ∈ A, D x ∈ A

def IsValuationFuchsian {B E : Type*} [Field B] [Field E] [Algebra B E]
    (D : E → E) (H : IntermediateField B E) : Prop :=
  ∀ V : ValuationSubring H,
    (∀ b : B, algebraMap B H b ∈ V) →
    ∀ x : H, x ∈ V → ∃ y : H, y ∈ V ∧ (y : E) = D (x : E)

def IsOneVariableFunctionField {B E : Type*} [Field B] [Field E] [Algebra B E]
    (A : IntermediateField B E) : Prop :=
  Algebra.trdeg B A = 1 ∧
    ∃ s : Finset E, IntermediateField.adjoin B (s : Set E) = A

-- Stating this proposition is not proving it. The additional hphi
-- follows from positivity and monotonicity of an admissible phi.
-- D ranges over the genuine derivations extending complex differentiation.
def EremenkoTarget : Prop :=
  ∀ (phi : ℝ → ℝ), AdmissiblePhi phi →
    ∀ (hphi : (1 : ℝ → ℝ) =O[atTop] phi)
      (D : Derivation ℤ AlgebroidField AlgebroidField),
    ExtendsMeromorphicDeriv D →
    ∀ A : IntermediateField (phiAlgebroidField phi hphi) AlgebroidField,
      IsOneVariableFunctionField A → IsDifferentialSubfield D A →
      ∃ H : IntermediateField (phiAlgebroidField phi hphi) AlgebroidField,
        H ≤ A ∧ Algebra.trdeg (phiAlgebroidField phi hphi) H = 1 ∧
        IsValuationFuchsian D H


-- R43: the genuine algebraic closure of a relatively algebraically
-- closed intermediate field is characterized by minimal coefficients.
-- This is the algebraic content of Eremenko's Proposition 1.
theorem algClosure_iff_minpoly_coeff_mem
    {B F E : Type*} [Field B] [Field F] [Field E]
    [Algebra B F] [Algebra F E] [Algebra B E] [IsScalarTower B F E]
    (x : E) (hx : IsIntegral F x)
    (hclosed : ∀ a : F, IsIntegral B a → a ∈ Set.range (algebraMap B F)) :
    x ∈ algebraicClosure B E ↔
      ∀ i : ℕ, (minpoly F x).coeff i ∈ Set.range (algebraMap B F) := by
  rw [mem_algebraicClosure_iff']
  constructor
  · intro h i
    apply hclosed
    exact Polynomial.isIntegral_coeff_of_dvd (minpoly B x) (minpoly F x)
      (minpoly.monic h) (minpoly.monic hx) (minpoly.dvd_map_of_isScalarTower B F x) i
  · intro h
    have hl : minpoly F x ∈ Polynomial.lifts (algebraMap B F) :=
      (Polynomial.lifts_iff_coeff_lifts _).2 h
    obtain ⟨p, hp, _, hmon⟩ :=
      Polynomial.lifts_and_natDegree_eq_and_monic hl (minpoly.monic hx)
    refine ⟨p, hmon, ?_⟩
    change Polynomial.aeval x p = 0
    rw [← Polynomial.aeval_map_algebraMap F x p, hp, minpoly.aeval]

theorem sequentialAlgebroidField_iff_minpoly_small
    (R : ℝ → ℕ → ℝ) (H : ℕ → ℝ)
    (hR : ∀ c ∈ Set.Ico (0 : ℝ) 1, Tendsto (R c) atTop atTop)
    (hH : Tendsto H atTop atTop) (x : AlgebroidField) :
    x ∈ sequentialAlgebroidField R H hR hH ↔
      ∀ i : ℕ, SeqSmall R H
        (MeromorphicOn.FunctionRing.characteristic ((minpoly MerField x).coeff i)) := by
  let B := sequentialMeromorphicField R H hR hH
  change x ∈ algebraicClosure B AlgebroidField ↔ _
  have hx : IsIntegral MerField x := isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic x)
  rw [algClosure_iff_minpoly_coeff_mem x hx]
  · constructor
    · intro h i
      obtain ⟨a, ha⟩ := h i
      have hm : (minpoly MerField x).coeff i ∈ B := by
        rw [← ha]
        exact a.property
      exact hm
    · intro h i
      have hm : (minpoly MerField x).coeff i ∈ B := h i
      exact ⟨⟨_, hm⟩, rfl⟩
  · intro a ha
    have hm : a ∈ B :=
      sequentialMeromorphicField_relatively_closed R H hR hH a ha.isAlgebraic
    exact ⟨⟨a, hm⟩, rfl⟩


-- Apply the same coefficient characterization to the actual base
-- field of EremenkoTarget, not only the auxiliary sequential field.
theorem phiAlgebroidField_iff_minpoly_bigO
    (phi : ℝ → ℝ) (hphi : (1 : ℝ → ℝ) =O[atTop] phi)
    (x : AlgebroidField) :
    x ∈ phiAlgebroidField phi hphi ↔
      ∀ i : ℕ, MeromorphicOn.FunctionRing.characteristic
        ((minpoly MerField x).coeff i) =O[atTop] phi := by
  let B := phiMeromorphicField phi hphi
  change x ∈ algebraicClosure B AlgebroidField ↔ _
  have hx : IsIntegral MerField x :=
    isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic x)
  rw [algClosure_iff_minpoly_coeff_mem x hx]
  · constructor
    · intro h i
      obtain ⟨a, ha⟩ := h i
      have hm : (minpoly MerField x).coeff i ∈ B := by
        rw [← ha]
        exact a.property
      exact hm
    · intro h i
      have hm : (minpoly MerField x).coeff i ∈ B := h i
      exact ⟨⟨_, hm⟩, rfl⟩
  · intro a ha
    have hm : a ∈ B :=
      MeromorphicOn.FunctionRing.mem_growthField_of_isAlgebraic
        (isGrowthClass_isBigO le_rfl hphi) ha.isAlgebraic
    exact ⟨⟨a, hm⟩, rfl⟩


-- R50: the actual original growth field is contained in the
-- sequential field whenever phi is small along the chosen radii.
-- No assumed closure or symbolic predicate is used here.
theorem phi_mem_implies_sequential_mem
    (phi : ℝ → ℝ) (hphi : (1 : ℝ → ℝ) =O[atTop] phi)
    (R : ℝ → ℕ → ℝ) (H : ℕ → ℝ)
    (hR : ∀ c ∈ Set.Ico (0 : ℝ) 1, Tendsto (R c) atTop atTop)
    (hH : Tendsto H atTop atTop)
    (hsmall : SeqSmall R H phi) (x : AlgebroidField)
    (hx : x ∈ phiAlgebroidField phi hphi) :
    x ∈ sequentialAlgebroidField R H hR hH := by
  apply (sequentialAlgebroidField_iff_minpoly_small R H hR hH x).2
  intro i c hc
  have hb := (phiAlgebroidField_iff_minpoly_bigO phi hphi x).1 hx i
  exact (hb.comp_tendsto (hR c hc)).trans_isLittleO (hsmall c hc)

-- Exact criterion for excluding the chosen witness from the actual
-- sequential small field. It suffices that a single minimal
-- coefficient is not small along one of the selected sequences.
theorem not_sequential_mem_of_coefficient
    (R : ℝ → ℕ → ℝ) (H : ℕ → ℝ)
    (hR : ∀ c ∈ Set.Ico (0 : ℝ) 1, Tendsto (R c) atTop atTop)
    (hH : Tendsto H atTop atTop) (x : AlgebroidField) (i : ℕ)
    (hc : ¬ SeqSmall R H
      (MeromorphicOn.FunctionRing.characteristic ((minpoly MerField x).coeff i))) :
    x ∉ sequentialAlgebroidField R H hR hH := by
  intro hx
  exact hc ((sequentialAlgebroidField_iff_minpoly_small R H hR hH x).1 hx i)


-- R53: the Gauss-norm factorization of a split polynomial. This
-- is the nonarchimedean core of local root pole counting.
-- v is a genuine multiplicative, nonarchimedean absolute value.
theorem gaussNorm_linear_factor {F : Type*} [Field F]
    (v : AbsoluteValue F ℝ) (x : F) :
    (Polynomial.X - Polynomial.C x).gaussNorm v 1 = max 1 (v x) := by
  let p : Polynomial F := Polynomial.X - Polynomial.C x
  change p.gaussNorm v 1 = _
  apply le_antisymm
  · obtain ⟨i, hi⟩ := p.exists_eq_gaussNorm v 1
    rw [hi, one_pow, mul_one]
    by_cases h0 : i = 0
    · subst i
      simpa [p, Polynomial.coeff_sub, v.map_neg] using (le_max_right (1 : ℝ) (v x))
    by_cases h1 : i = 1
    · subst i
      simpa [p, Polynomial.coeff_sub, v.map_one] using (le_max_left (1 : ℝ) (v x))
    have hz : p.coeff i = 0 := by
      simp [p, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, h0, h1, Ne.symm h0, Ne.symm h1]
    rw [hz, map_zero]
    exact zero_le_one.trans (le_max_left _ _)
  · apply max_le
    · have h := p.le_gaussNorm v (by norm_num : (0 : ℝ) ≤ 1) 1
      simpa [p, Polynomial.coeff_sub, v.map_one] using h
    · have h := p.le_gaussNorm v (by norm_num : (0 : ℝ) ≤ 1) 0
      simpa [p, Polynomial.coeff_sub, v.map_neg] using h

theorem gaussNorm_split_product {F : Type*} [Field F]
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (roots : List F) :
    ((roots.map (fun x => Polynomial.X - Polynomial.C x)).prod).gaussNorm v 1 =
      (roots.map (fun x => max 1 (v x))).prod := by
  induction roots with
  | nil =>
    change (1 : Polynomial F).gaussNorm v 1 = 1
    calc
      _ = (Polynomial.C (1 : F)).gaussNorm v 1 := by rw [Polynomial.C_1]
      _ = 1 := by rw [Polynomial.gaussNorm_C, v.map_one]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Polynomial.gaussNorm_mul hv (by norm_num : (0 : ℝ) < 1),
      gaussNorm_linear_factor, ih]

-- Including the leading coefficient gives exactly the normalized
-- local root-counting identity in multiplicative form.
theorem gaussNorm_scaled_split_product {F : Type*} [Field F]
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v)
    (a : F) (roots : List F) :
    (Polynomial.C a *
      (roots.map (fun x => Polynomial.X - Polynomial.C x)).prod).gaussNorm v 1 =
      v a * (roots.map (fun x => max 1 (v x))).prod := by
  rw [Polynomial.gaussNorm_mul hv (by norm_num : (0 : ℝ) < 1),
    Polynomial.gaussNorm_C, gaussNorm_split_product v hv]


-- R57: the actual additive valuation of a global meromorphic
-- function at a complex point. It is not a stipulated map.
theorem complex_univ_preperfect : Preperfect (Set.univ : Set ℂ) :=
  (isPreconnected_univ : IsPreconnected (Set.univ : Set ℂ)).preperfect_of_nontrivial
    Set.nontrivial_univ

noncomputable def meromorphicLocalValuation (a : ℂ) :
    AddValuation MerField (WithTop ℤ) :=
  AddValuation.of (fun f => MeromorphicOn.FunctionRing.orderAt f a)
    (MeromorphicOn.FunctionRing.orderAt_zero complex_univ_preperfect (Set.mem_univ a))
    (MeromorphicOn.FunctionRing.orderAt_one complex_univ_preperfect (Set.mem_univ a))
    (MeromorphicOn.FunctionRing.min_orderAt_le_orderAt_add
      complex_univ_preperfect (Set.mem_univ a))
    (MeromorphicOn.FunctionRing.orderAt_mul complex_univ_preperfect (Set.mem_univ a))

theorem meromorphicLocalValuation_finite (a : ℂ) (f : MerField) (hf : f ≠ 0) :
    meromorphicLocalValuation a f ≠ ⊤ := by
  change MeromorphicOn.FunctionRing.orderAt f a ≠ ⊤
  exact MeromorphicOn.FunctionRing.orderAt_ne_top isPreconnected_univ
    Set.nontrivial_univ hf (Set.mem_univ a)


theorem meromorphicLocalValuation_representative (a : ℂ) (f : ℂ → ℂ)
    (hf : Meromorphic f) :
    meromorphicLocalValuation a hf.toFunctionRing = meromorphicOrderAt f a := by
  change MeromorphicOn.FunctionRing.orderAt hf.toFunctionRing a = _
  exact MeromorphicOn.FunctionRing.orderAt_coe complex_univ_preperfect
    hf.meromorphicOn (Set.mem_univ a) rfl

theorem meromorphicLocalValuation_logDeriv (a : ℂ) (f : ℂ → ℂ)
    (hf : Meromorphic f) (hg : Meromorphic (logDeriv f))
    (h₁ : meromorphicLocalValuation a hf.toFunctionRing ≠ 0)
    (h₂ : meromorphicLocalValuation a hf.toFunctionRing ≠ ⊤) :
    meromorphicLocalValuation a hg.toFunctionRing = -1 := by
  rw [meromorphicLocalValuation_representative] at h₁ h₂ ⊢
  exact meromorphicOrderAt_logDeriv_eq_neg_one h₁ h₂


-- R58: actual derivation on the quotient field of meromorphic functions.
-- Codiscrete equality, rather than pointwise equality at poles, is essential.
noncomputable def meromorphicDerivative (a : MerField) : MerField :=
  (MeromorphicOn.FunctionRing.meromorphic_out a).deriv.toFunctionRing

theorem meromorphicDerivative_rep (f : ℂ → ℂ) (hf : Meromorphic f) :
    meromorphicDerivative hf.toFunctionRing = hf.deriv.toFunctionRing := by
  apply Subtype.ext
  exact Filter.Germ.coe_eq.2 hf.eventuallyEq_out_toFunctionRing.codiscrete_deriv.symm

theorem meromorphicDerivative_add (a b : MerField) :
    meromorphicDerivative (a + b) = meromorphicDerivative a + meromorphicDerivative b := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.2
  have ha := MeromorphicOn.FunctionRing.meromorphic_out a
  have hb := MeromorphicOn.FunctionRing.meromorphic_out b
  refine (MeromorphicOn.FunctionRing.out_add a b).codiscrete_deriv.trans ?_
  filter_upwards [MeromorphicOn.eventually_codiscreteWithin_analyticAt _ ha.meromorphicOn,
    MeromorphicOn.eventually_codiscreteWithin_analyticAt _ hb.meromorphicOn] with z hz hw
  exact deriv_add hz.differentiableAt hw.differentiableAt

theorem meromorphicDerivative_mul (a b : MerField) :
    meromorphicDerivative (a * b) = a * meromorphicDerivative b + b * meromorphicDerivative a := by
  apply Subtype.ext
  have ha := MeromorphicOn.FunctionRing.meromorphic_out a
  have hb := MeromorphicOn.FunctionRing.meromorphic_out b
  -- Express the factors by the chosen representatives before applying Leibniz.
  change ((deriv (MeromorphicOn.FunctionRing.out (a*b)) : ℂ → ℂ) :
    Filter.Germ (codiscreteWithin (Set.univ : Set ℂ)) ℂ) =
    a.val *
      ((deriv (MeromorphicOn.FunctionRing.out b) : ℂ → ℂ) : Filter.Germ (codiscreteWithin (Set.univ : Set ℂ)) ℂ) +
    b.val *
      ((deriv (MeromorphicOn.FunctionRing.out a) : ℂ → ℂ) : Filter.Germ (codiscreteWithin (Set.univ : Set ℂ)) ℂ)
  rw [← MeromorphicOn.FunctionRing.coe_out a, ← MeromorphicOn.FunctionRing.coe_out b]
  apply Filter.Germ.coe_eq.2
  refine (MeromorphicOn.FunctionRing.out_mul a b).codiscrete_deriv.trans ?_
  filter_upwards [MeromorphicOn.eventually_codiscreteWithin_analyticAt _ ha.meromorphicOn,
    MeromorphicOn.eventually_codiscreteWithin_analyticAt _ hb.meromorphicOn] with z hz hw
  rw [deriv_mul hz.differentiableAt hw.differentiableAt]
  ring


-- Package the proven operations as a genuine Mathlib derivation.
noncomputable def meromorphicDifferential : Differential MerField where
  deriv := Derivation.mk'
    ({ toFun := meromorphicDerivative
       map_zero' := by
         have h := meromorphicDerivative_add (0 : MerField) 0
         simp only [zero_add] at h
         exact (add_eq_left.mp h.symm)
       map_add' := meromorphicDerivative_add } : MerField →+ MerField).toIntLinearMap
    (by
      intro a b
      exact meromorphicDerivative_mul a b)

noncomputable def meromorphicDerivation := @Differential.deriv MerField _ meromorphicDifferential

theorem meromorphicDerivation_rep (f : ℂ → ℂ) (hf : Meromorphic f) :
    meromorphicDerivation hf.toFunctionRing = hf.deriv.toFunctionRing :=
  meromorphicDerivative_rep f hf


-- R59: algebraic extension via the implicit minimal-polynomial formula.
-- The verification uses genuine finite-dimensional differential algebras,
-- not an assumption that an extension derivation already exists on E.
noncomputable def algebraicDerivativeCandidate
    (F E : Type*) [Field F] [Field E] [Algebra F E] [Differential F] (x : E) : E :=
  -Polynomial.aeval x (Differential.mapCoeffs (minpoly F x)) /
    Polynomial.aeval x (Polynomial.derivative (minpoly F x))

theorem algebraicCandidate_agrees_finite
    {F E : Type*} [Field F] [Field E] [CharZero F] [Algebra F E] [Differential F]
    (J : IntermediateField F E) [FiniteDimensional F J] (x : J) :
    algebraicDerivativeCandidate F E (x : E) = (Differential.deriv x : J) := by
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hn : Polynomial.aeval x (Polynomial.derivative (minpoly F x)) ≠ 0 :=
    (minpoly.irreducible hx).separable.aeval_derivative_ne_zero (minpoly.aeval F x)
  have he := Differential.deriv_aeval_eq x (minpoly F x)
  rw [minpoly.aeval, map_zero] at he
  have hd : Differential.deriv x =
      -Polynomial.aeval x (Differential.mapCoeffs (minpoly F x)) /
        Polynomial.aeval x (Polynomial.derivative (minpoly F x)) := by
    apply (eq_div_iff hn).2
    linear_combination -he
  unfold algebraicDerivativeCandidate
  rw [show minpoly F (x : E) = minpoly F x from minpoly.algHom_eq J.val J.val.injective x]
  rw [IntermediateField.aeval_coe, IntermediateField.aeval_coe, hd]
  rfl

theorem algebraicCandidate_add
    {F E : Type*} [Field F] [Field E] [CharZero F] [Algebra F E] [Differential F]
    [Algebra.IsAlgebraic F E] (x y : E) :
    algebraicDerivativeCandidate F E (x+y) =
      algebraicDerivativeCandidate F E x + algebraicDerivativeCandidate F E y := by
  let J := IntermediateField.adjoin F ({x,y} : Set E)
  letI : FiniteDimensional F J :=
    IntermediateField.finiteDimensional_adjoin_pair
      (Algebra.IsIntegral.isIntegral x) (Algebra.IsIntegral.isIntegral y)
  let a : J := ⟨x, IntermediateField.mem_adjoin_pair_left F x y⟩
  let b : J := ⟨y, IntermediateField.mem_adjoin_pair_right F x y⟩
  change algebraicDerivativeCandidate F E ((a+b : J) : E) =
    algebraicDerivativeCandidate F E (a : E) + algebraicDerivativeCandidate F E (b : E)
  rw [algebraicCandidate_agrees_finite J (a+b), algebraicCandidate_agrees_finite J a,
    algebraicCandidate_agrees_finite J b, map_add]
  rfl

theorem algebraicCandidate_mul
    {F E : Type*} [Field F] [Field E] [CharZero F] [Algebra F E] [Differential F]
    [Algebra.IsAlgebraic F E] (x y : E) :
    algebraicDerivativeCandidate F E (x*y) =
      x * algebraicDerivativeCandidate F E y + y * algebraicDerivativeCandidate F E x := by
  let J := IntermediateField.adjoin F ({x,y} : Set E)
  letI : FiniteDimensional F J :=
    IntermediateField.finiteDimensional_adjoin_pair
      (Algebra.IsIntegral.isIntegral x) (Algebra.IsIntegral.isIntegral y)
  let a : J := ⟨x, IntermediateField.mem_adjoin_pair_left F x y⟩
  let b : J := ⟨y, IntermediateField.mem_adjoin_pair_right F x y⟩
  change algebraicDerivativeCandidate F E ((a*b : J) : E) =
    (a : E) * algebraicDerivativeCandidate F E (b : E) +
      (b : E) * algebraicDerivativeCandidate F E (a : E)
  rw [algebraicCandidate_agrees_finite J (a*b), algebraicCandidate_agrees_finite J a,
    algebraicCandidate_agrees_finite J b, Derivation.leibniz]
  rfl

noncomputable def algebraicExtensionDerivation
    (F E : Type*) [Field F] [Field E] [CharZero F] [Algebra F E] [Differential F]
    [Algebra.IsAlgebraic F E] : Derivation ℤ E E :=
  Derivation.mk'
    ({ toFun := algebraicDerivativeCandidate F E
       map_zero' := by
         have h := algebraicCandidate_add (F := F) (0 : E) 0
         simp only [zero_add] at h
         exact add_eq_left.mp h.symm
       map_add' := algebraicCandidate_add } : E →+ E).toIntLinearMap
    (by intro a b; exact algebraicCandidate_mul a b)

theorem algebraicExtensionDerivation_extends
    {F E : Type*} [Field F] [Field E] [CharZero F] [Algebra F E] [Differential F]
    [Algebra.IsAlgebraic F E] (x : F) :
    algebraicExtensionDerivation F E (algebraMap F E x) =
      algebraMap F E (Differential.deriv x) := by
  let J : IntermediateField F E := ⊥
  letI : FiniteDimensional F J := inferInstance
  let a : J := algebraMap F J x
  change algebraicDerivativeCandidate F E (a : E) = _
  rw [algebraicCandidate_agrees_finite J a]
  change ((Differential.deriv (algebraMap F J x) : J) : E) = _
  rw [DifferentialAlgebra.deriv_algebraMap]
  rfl

noncomputable def actualAlgebroidDerivation : Derivation ℤ AlgebroidField AlgebroidField :=
  letI : Differential MerField := meromorphicDifferential
  letI : CharZero MerField := Algebra.charZero_of_charZero ℂ MerField
  algebraicExtensionDerivation MerField AlgebroidField

theorem actualAlgebroidDerivation_extends :
    ExtendsMeromorphicDeriv actualAlgebroidDerivation := by
  intro f hf hdf
  letI : Differential MerField := meromorphicDifferential
  letI : CharZero MerField := Algebra.charZero_of_charZero ℂ MerField
  change algebraicExtensionDerivation MerField AlgebroidField
    (algebraMap MerField AlgebroidField hf.toFunctionRing) = _
  rw [algebraicExtensionDerivation_extends]
  exact congrArg (algebraMap MerField AlgebroidField) (meromorphicDerivation_rep f hf)


-- The growth-class constant assumption in EremenkoTarget is
-- automatic from the hypotheses on phi in the source conjecture.
theorem admissiblePhi_one_bigO (phi : ℝ → ℝ) (hphi : AdmissiblePhi phi) :
    (1 : ℝ → ℝ) =O[atTop] phi := by
  have hp : 0 < phi 0 := hphi.2.2.1 0 le_rfl
  refine IsBigO.of_bound (1 / phi 0) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  have hle : phi 0 ≤ phi r := hphi.2.1 hr
  rw [Pi.one_apply, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
    Real.norm_of_nonneg (hp.le.trans hle)]
  calc
    (1 : ℝ) = (1 / phi 0) * phi 0 := by field_simp
    _ ≤ (1 / phi 0) * phi r := mul_le_mul_of_nonneg_left hle (by positivity)


-- R68: any derivation of an algebraic extension agreeing on the
-- base is the explicit minimal-polynomial derivation. This rules
-- out a vacuous or unintended choice of D in the final target.
theorem algebraicExtensionDerivation_unique
    {F E : Type*} [Field F] [Field E] [CharZero F] [Algebra F E]
    [Differential F] [Algebra.IsAlgebraic F E]
    (D : Derivation ℤ E E)
    (hD : ∀ a : F, D (algebraMap F E a) = algebraMap F E (Differential.deriv a)) :
    D = algebraicExtensionDerivation F E := by
  letI : Differential E := ⟨D⟩
  letI : DifferentialAlgebra F E := ⟨hD⟩
  apply DFunLike.ext
  intro x
  change Differential.deriv x = algebraicDerivativeCandidate F E x
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hn : Polynomial.aeval x (Polynomial.derivative (minpoly F x)) ≠ 0 :=
    (minpoly.irreducible hx).separable.aeval_derivative_ne_zero (minpoly.aeval F x)
  have he := Differential.deriv_aeval_eq x (minpoly F x)
  rw [minpoly.aeval, map_zero] at he
  unfold algebraicDerivativeCandidate
  apply (eq_div_iff hn).2
  linear_combination -he

theorem actualAlgebroidDerivation_unique
    (D : Derivation ℤ AlgebroidField AlgebroidField)
    (hD : ExtendsMeromorphicDeriv D) :
    D = actualAlgebroidDerivation := by
  letI : Differential MerField := meromorphicDifferential
  letI : CharZero MerField := Algebra.charZero_of_charZero ℂ MerField
  change D = algebraicExtensionDerivation MerField AlgebroidField
  apply algebraicExtensionDerivation_unique
  intro a
  let f := MeromorphicOn.FunctionRing.out a
  have hf : Meromorphic f := MeromorphicOn.FunctionRing.meromorphic_out a
  have ha : hf.toFunctionRing = a := by
    apply Subtype.ext
    exact MeromorphicOn.FunctionRing.coe_out a
  have he := hD f hf hf.deriv
  rw [ha] at he
  change D (algebraMap MerField AlgebroidField a) =
    algebraMap MerField AlgebroidField (meromorphicDerivation a)
  rw [← ha, meromorphicDerivation_rep]
  exact hD f hf hf.deriv


-- R85: actual stable valuation rings descend by comap. The one
-- geometric hypothesis is exposed explicitly: extension of the places
-- of H to J. No stability hypothesis on the smaller valuation ring.
theorem valuationFuchsian_restrict_of_place_extension
    {B E : Type*} [Field B] [Field E] [Algebra B E]
    (D : E → E) {H J : IntermediateField B E} (hHJ : H ≤ J)
    (hH : IsDifferentialSubfield D H) (hJ : IsValuationFuchsian D J)
    (hExt : ∀ V : ValuationSubring H,
      (∀ b : B, algebraMap B H b ∈ V) →
      ∃ W : ValuationSubring J,
        W.comap (IntermediateField.inclusion hHJ).toRingHom = V) :
    IsValuationFuchsian D H := by
  intro V hV x hx
  obtain ⟨W, hW⟩ := hExt V hV
  let i : H →ₐ[B] J := IntermediateField.inclusion hHJ
  have hbase : ∀ b : B, algebraMap B J b ∈ W := by
    intro b
    have hb := hV b
    rw [← hW] at hb
    change i (algebraMap B H b) ∈ W at hb
    rw [i.commutes] at hb
    exact hb
  have hxW : i x ∈ W := by
    rw [← hW] at hx
    exact hx
  obtain ⟨y, hy, hyD⟩ := hJ W hbase (i x) hxW
  let yH : H := ⟨D (x : E), hH (x : E) x.property⟩
  refine ⟨yH, ?_, rfl⟩
  rw [← hW]
  change i yH ∈ W
  have he : i yH = y := by
    apply Subtype.ext
    exact hyD.symm
  rw [he]
  exact hy

-- The trivial valuation ring in the target already enforces that
-- the putative Fuchsian subfield is a differential subfield.
theorem valuationFuchsian_isDifferentialSubfield
    {B E : Type*} [Field B] [Field E] [Algebra B E]
    (D : E → E) (H : IntermediateField B E)
    (h : IsValuationFuchsian D H) : IsDifferentialSubfield D H := by
  intro x hx
  let a : H := ⟨x, hx⟩
  obtain ⟨y, _, hy⟩ := h (⊤ : ValuationSubring H)
    (by intro b; simp) a (by simp)
  change (y : E) = D x at hy
  rw [← hy]
  exact y.property



-- R86: additive logarithmic form of the genuine Gauss norm
-- factorization. This is the finite local count, before the analytic
-- identification with normalized Puiseux orders and Jensen weights.
theorem rootMaxProduct_ge_one {F : Type*} [Field F]
    (v : AbsoluteValue F ℝ) (roots : List F) :
    1 ≤ (roots.map (fun x => max 1 (v x))).prod := by
  induction roots with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    calc
      1 = 1 * 1 := by norm_num
      _ ≤ max 1 (v x) * (xs.map (fun x => max 1 (v x))).prod :=
        mul_le_mul (le_max_left _ _) ih (by norm_num) (by positivity)

theorem log_rootMaxProduct {F : Type*} [Field F]
    (v : AbsoluteValue F ℝ) (roots : List F) :
    Real.log ((roots.map (fun x => max 1 (v x))).prod) =
      (roots.map (fun x => Real.log (max 1 (v x)))).sum := by
  induction roots with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hx : 0 < max 1 (v x) := zero_lt_one.trans_le (le_max_left _ _)
    have hxs : 0 < (xs.map (fun x => max 1 (v x))).prod :=
      zero_lt_one.trans_le (rootMaxProduct_ge_one v xs)
    rw [Real.log_mul hx.ne' hxs.ne', ih]

theorem log_gaussNorm_split_product {F : Type*} [Field F]
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (roots : List F) :
    Real.log (((roots.map (fun x => Polynomial.X - Polynomial.C x)).prod).gaussNorm v 1) =
      (roots.map (fun x => Real.log (max 1 (v x)))).sum := by
  rw [gaussNorm_split_product v hv, log_rootMaxProduct]

theorem log_coeff_le_root_log_sum {F : Type*} [Field F]
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (roots : List F) (i : ℕ) :
    Real.log (max 1 (v (((roots.map (fun x => Polynomial.X - Polynomial.C x)).prod).coeff i))) ≤
      (roots.map (fun x => Real.log (max 1 (v x)))).sum := by
  let p : Polynomial F := (roots.map (fun x => Polynomial.X - Polynomial.C x)).prod
  have hp : 1 ≤ p.gaussNorm v 1 := by
    change 1 ≤ ((roots.map (fun x => Polynomial.X - Polynomial.C x)).prod).gaussNorm v 1
    rw [gaussNorm_split_product v hv]
    exact rootMaxProduct_ge_one v roots
  have hc : v (p.coeff i) ≤ p.gaussNorm v 1 := by
    simpa using p.le_gaussNorm v (by norm_num : (0 : ℝ) ≤ 1) i
  have hm : max 1 (v (p.coeff i)) ≤ p.gaussNorm v 1 := max_le hp hc
  change Real.log (max 1 (v (p.coeff i))) ≤ _
  calc
    _ ≤ Real.log (p.gaussNorm v 1) :=
      Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) hm
    _ = _ := log_gaussNorm_split_product v hv roots



-- R87: general extension of valuation rings along field embeddings.
-- Mathlib's local domination theorem supplies the actual valuation
-- ring. Reflection of units proves equality of the restriction,
-- eliminating the need to first construct a curve-place expansion.
theorem valuationSubring_exists_extension
    {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, W.comap f = V := by
  letI : IsLocalRing V.toSubring := inferInstanceAs (IsLocalRing V)
  let g : V.toSubring →+* L := f.comp V.toSubring.subtype
  obtain ⟨W, hW, hlocal⟩ := IsLocalRing.exists_factor_valuationRing g
  letI : IsLocalHom (g.codRestrict W.toSubring hW) := hlocal
  refine ⟨W, ?_⟩
  ext x
  constructor
  · intro hx
    by_contra hn
    have hx0 : x ≠ 0 := by
      intro h
      subst x
      exact hn V.zero_mem
    have hxi : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hn
    let a : V.toSubring := ⟨x⁻¹, hxi⟩
    let b : W.toSubring := ⟨f x, hx⟩
    have hu : IsUnit ((g.codRestrict W.toSubring hW) a) := by
      apply isUnit_iff_exists_inv.mpr
      refine ⟨b, ?_⟩
      apply Subtype.ext
      change f (x⁻¹) * f x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have ha : IsUnit a := IsUnit.of_map (g.codRestrict W.toSubring hW) a hu
    obtain ⟨a', ha'⟩ := isUnit_iff_exists_inv.mp ha
    have hm : x⁻¹ * (a' : K) = 1 := congrArg Subtype.val ha'
    have he : (a' : K) = x := by
      calc
        _ = x * (x⁻¹ * (a' : K)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
        _ = x := by rw [hm, mul_one]
    exact hn (he ▸ a'.property)
  · intro hx
    exact hW ⟨x, hx⟩

-- No place-extension hypothesis survives in this theorem.
theorem valuationFuchsian_restrict
    {B E : Type*} [Field B] [Field E] [Algebra B E]
    (D : E → E) {H J : IntermediateField B E} (hHJ : H ≤ J)
    (hH : IsDifferentialSubfield D H) (hJ : IsValuationFuchsian D J) :
    IsValuationFuchsian D H := by
  apply valuationFuchsian_restrict_of_place_extension D hHJ hH hJ
  intro V _
  exact valuationSubring_exists_extension (IntermediateField.inclusion hHJ).toRingHom V



-- R89: combine the actual meromorphic proximity and pole counting
-- theorems, and then the exceptional-set-free two-radius estimate.
theorem meromorphic_characteristic_deriv_bound
    (f : ℂ → ℂ) (hf : Meromorphic f)
    (hnz : ∀ z, meromorphicOrderAt f z ≠ ⊤)
    (r : ℝ) (hr : 1 ≤ r) :
    ValueDistribution.characteristic (deriv f) ⊤ r ≤
      2 * ValueDistribution.characteristic f ⊤ r +
        ValueDistribution.proximity (logDeriv f) ⊤ r := by
  have hp := ValueDistribution.proximity_deriv_top_le hf hnz
    (by linarith : r ≠ 0)
  have hc := congrFun (ValueDistribution.logCounting_deriv_top hf) r
  have ht := ValueDistribution.truncatedLogCounting_le
    (f := f) (a := (⊤ : WithTop ℂ)) hr
  have hn : 0 ≤ ValueDistribution.proximity f ⊤ r :=
    ValueDistribution.proximity_nonneg (f := f) (a := (⊤ : WithTop ℂ)) r
  simp only [Pi.add_apply] at hc
  simp only [ValueDistribution.characteristic, Pi.add_apply]
  linarith

open scoped Real in
theorem meromorphic_characteristic_deriv_two_radius
    (f : ℂ → ℂ) (hf : Meromorphic f)
    (hnz : ∀ z, meromorphicOrderAt f z ≠ ⊤) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r R : ℝ, 1 ≤ r → r < R →
      ValueDistribution.characteristic (deriv f) ⊤ r ≤
        2 * ValueDistribution.characteristic f ⊤ r +
        c * (log⁺ (ValueDistribution.characteristic f ⊤ R) +
          Real.log R + log⁺ (R - r)⁻¹ + 1) := by
  obtain ⟨c, hc, h⟩ := ValueDistribution.exists_proximity_logDeriv_le hf
  refine ⟨c, hc, ?_⟩
  intro r R hr hR
  have hb := meromorphic_characteristic_deriv_bound f hf hnz r hr
  have hl := h r R hr hR
  linarith



-- R90: the actual sequential smallness predicate is stable under
-- meromorphic differentiation on any radius family with the two
-- explicit geometric error terms small. The final chosen radii still
-- have to be constructed and these hypotheses discharged.
open scoped Real in
theorem seqSmall_meromorphic_deriv
    (R : ℝ → ℕ → ℝ) (H : ℕ → ℝ)
    (hR : ∀ c ∈ Set.Ico (0 : ℝ) 1, Tendsto (R c) atTop atTop)
    (hH : Tendsto H atTop atTop)
    (hord : ∀ c ∈ Set.Ico (0 : ℝ) 1, ∀ c' ∈ Set.Ico (0 : ℝ) 1,
      c < c' → ∀ᶠ j in atTop, R c j < R c' j)
    (hlogR : SeqSmall R H Real.log)
    (hgap : ∀ c ∈ Set.Ico (0 : ℝ) 1, ∀ c' ∈ Set.Ico (0 : ℝ) 1,
      c < c' → (fun j => log⁺ (R c' j - R c j)⁻¹) =o[atTop] H)
    (f : ℂ → ℂ) (hf : Meromorphic f)
    (hnz : ∀ z, meromorphicOrderAt f z ≠ ⊤)
    (hs : SeqSmall R H (ValueDistribution.characteristic f ⊤)) :
    SeqSmall R H (ValueDistribution.characteristic (deriv f) ⊤) := by
  obtain ⟨C, hC, hb⟩ := meromorphic_characteristic_deriv_two_radius f hf hnz
  intro c hc
  let c' := (c + 1) / 2
  have hc' : c' ∈ Set.Ico (0 : ℝ) 1 := by
    constructor <;> dsimp [c'] <;> linarith [hc.1, hc.2]
  have hcc' : c < c' := by dsimp [c']; linarith [hc.2]
  have hlogT : (fun j => log⁺ (ValueDistribution.characteristic f ⊤ (R c' j)))
      =o[atTop] H := by
    refine (IsBigO.of_bound 1 ?_).trans_isLittleO (hs c' hc')
    apply Eventually.of_forall
    intro j
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg, one_mul]
    exact Real.posLog_le_abs _
  have hone : (fun _ : ℕ => (1 : ℝ)) =o[atTop] H :=
    (seqSmall_isGrowthClass R H hR hH).const 1 c hc
  have herr := (((hlogT.add (hlogR c' hc')).add
    (hgap c hc c' hc' hcc')).add hone).const_mul_left C
  have hsum := ((hs c hc).const_mul_left 2).add herr
  refine (IsBigO.of_bound 1 ?_).trans_isLittleO hsum
  filter_upwards [(hR c hc).eventually (eventually_ge_atTop (1 : ℝ)),
    hord c hc c' hc' hcc'] with j hr hlt
  have h := hb (R c j) (R c' j) hr hlt
  have hn := ValueDistribution.characteristic_nonneg
    (f := deriv f) (a := (⊤ : WithTop ℂ)) hr
  change ‖ValueDistribution.characteristic (deriv f) ⊤ (R c j)‖ ≤
    1 * ‖2 * ValueDistribution.characteristic f ⊤ (R c j) +
      C * (log⁺ (ValueDistribution.characteristic f ⊤ (R c' j)) +
        Real.log (R c' j) + log⁺ (R c' j - R c j)⁻¹ + 1)‖
  rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg (hn.trans h), one_mul]
  exact h



-- R93: transfer sequential differential stability from ordinary
-- meromorphic representatives to the actual quotient field. The zero
-- element is treated separately and the nonzero case uses finite order
-- at every point; no pointwise equality at poles is assumed.
open scoped Real in
theorem sequentialMeromorphicField_deriv_stable
    (R : ℝ → ℕ → ℝ) (H : ℕ → ℝ)
    (hR : ∀ c ∈ Set.Ico (0 : ℝ) 1, Tendsto (R c) atTop atTop)
    (hH : Tendsto H atTop atTop)
    (hord : ∀ c ∈ Set.Ico (0 : ℝ) 1, ∀ c' ∈ Set.Ico (0 : ℝ) 1,
      c < c' → ∀ᶠ j in atTop, R c j < R c' j)
    (hlogR : SeqSmall R H Real.log)
    (hgap : ∀ c ∈ Set.Ico (0 : ℝ) 1, ∀ c' ∈ Set.Ico (0 : ℝ) 1,
      c < c' → (fun j => log⁺ (R c' j - R c j)⁻¹) =o[atTop] H) :
    IsDifferentialSubfield meromorphicDerivation
      (sequentialMeromorphicField R H hR hH) := by
  intro a ha
  by_cases hz : a = 0
  · rw [hz, map_zero]
    exact (sequentialMeromorphicField R H hR hH).zero_mem
  let f := MeromorphicOn.FunctionRing.out a
  have hf : Meromorphic f := MeromorphicOn.FunctionRing.meromorphic_out a
  have he : hf.toFunctionRing = a := by
    apply Subtype.ext
    exact MeromorphicOn.FunctionRing.coe_out a
  have hnz : ∀ z, meromorphicOrderAt f z ≠ ⊤ := by
    intro z
    rw [← meromorphicLocalValuation_representative z f hf, he]
    exact meromorphicLocalValuation_finite z a hz
  have hs : SeqSmall R H (ValueDistribution.characteristic f ⊤) := by
    intro c hc
    have hh := (mem_sequentialMeromorphicField_iff R H hR hH a).mp ha c hc
    apply hh.congr' ?_ (EventuallyEq.rfl)
    filter_upwards [(hR c hc).eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    rw [← he, MeromorphicOn.FunctionRing.characteristic_toFunctionRing hf
      (by linarith : R c j ≠ 0)]
  have hd := seqSmall_meromorphic_deriv R H hR hH hord hlogR hgap f hf hnz hs
  rw [← he, meromorphicDerivation_rep f hf]
  apply (mem_sequentialMeromorphicField_iff R H hR hH _).mpr
  intro c hc
  apply (hd c hc).congr' ?_ (EventuallyEq.rfl)
  filter_upwards [(hR c hc).eventually (eventually_ge_atTop (1 : ℝ))] with j hj
  rw [MeromorphicOn.FunctionRing.characteristic_toFunctionRing hf.deriv
    (by linarith : R c j ≠ 0)]



-- R94: equip the *actual* stable intermediate field with the
-- restricted derivation, and transfer stability to its relative
-- algebraic closure by the separable minimal-polynomial formula.
theorem actualAlgebroidDerivation_on_merField (a : MerField) :
    actualAlgebroidDerivation (algebraMap MerField AlgebroidField a) =
      algebraMap MerField AlgebroidField (meromorphicDerivation a) := by
  letI : Differential MerField := meromorphicDifferential
  letI : CharZero MerField := Algebra.charZero_of_charZero ℂ MerField
  exact algebraicExtensionDerivation_extends a

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem stableMeromorphicSubfield_algClosure_deriv_stable
    (S : IntermediateField ℂ MerField)
    (hS : IsDifferentialSubfield meromorphicDerivation S) :
    IsDifferentialSubfield actualAlgebroidDerivation
      (algebraicClosure S AlgebroidField) := by
  letI : Algebra ℤ S := Ring.toIntAlgebra S
  let d : S →+ S :=
    { toFun := fun a => ⟨meromorphicDerivation (a : MerField), hS _ a.property⟩
      map_zero' := by
        apply Subtype.ext
        exact map_zero meromorphicDerivation
      map_add' := by
        intro a b
        apply Subtype.ext
        exact map_add meromorphicDerivation (a : MerField) (b : MerField) }
  letI : Differential S := ⟨Derivation.mk' d.toIntLinearMap (by
    intro a b
    apply Subtype.ext
    exact meromorphicDerivation.leibniz (a : MerField) (b : MerField))⟩
  letI : Differential AlgebroidField := ⟨actualAlgebroidDerivation⟩
  letI : DifferentialAlgebra S AlgebroidField := ⟨by
    intro a
    change actualAlgebroidDerivation (algebraMap MerField AlgebroidField (a : MerField)) =
      algebraMap MerField AlgebroidField (meromorphicDerivation (a : MerField))
    exact actualAlgebroidDerivation_on_merField a⟩
  letI : CharZero S := Algebra.charZero_of_charZero ℂ S
  intro x hx
  have hi : IsIntegral S x := mem_algebraicClosure_iff'.mp hx
  have hn : Polynomial.aeval x (Polynomial.derivative (minpoly S x)) ≠ 0 :=
    (minpoly.irreducible hi).separable.aeval_derivative_ne_zero (minpoly.aeval S x)
  have he := Differential.deriv_aeval_eq x (minpoly S x)
  rw [minpoly.aeval, map_zero] at he
  have hd : Differential.deriv x =
      -Polynomial.aeval x (Differential.mapCoeffs (minpoly S x)) /
        Polynomial.aeval x (Polynomial.derivative (minpoly S x)) := by
    apply (eq_div_iff hn).2
    linear_combination -he
  let y : algebraicClosure S AlgebroidField := ⟨x, hx⟩
  have hm (p : Polynomial S) :
      Polynomial.aeval x p ∈ algebraicClosure S AlgebroidField := by
    change Polynomial.aeval (y : AlgebroidField) p ∈ algebraicClosure S AlgebroidField
    rw [IntermediateField.aeval_coe]
    exact (Polynomial.aeval y p).property
  change Differential.deriv x ∈ algebraicClosure S AlgebroidField
  rw [hd]
  exact div_mem (neg_mem (hm _)) (hm _)

open scoped Real in
theorem sequentialAlgebroidField_deriv_stable
    (R : ℝ → ℕ → ℝ) (H : ℕ → ℝ)
    (hR : ∀ c ∈ Set.Ico (0 : ℝ) 1, Tendsto (R c) atTop atTop)
    (hH : Tendsto H atTop atTop)
    (hord : ∀ c ∈ Set.Ico (0 : ℝ) 1, ∀ c' ∈ Set.Ico (0 : ℝ) 1,
      c < c' → ∀ᶠ j in atTop, R c j < R c' j)
    (hlogR : SeqSmall R H Real.log)
    (hgap : ∀ c ∈ Set.Ico (0 : ℝ) 1, ∀ c' ∈ Set.Ico (0 : ℝ) 1,
      c < c' → (fun j => log⁺ (R c' j - R c j)⁻¹) =o[atTop] H) :
    IsDifferentialSubfield actualAlgebroidDerivation
      (sequentialAlgebroidField R H hR hH) :=
  stableMeromorphicSubfield_algClosure_deriv_stable _
    (sequentialMeromorphicField_deriv_stable R H hR hH hord hlogR hgap)



-- R96: the exact radius family used in the proof satisfies all
-- analytic stability hypotheses, once the large-scale sequence has
-- been selected. In particular the reciprocal gap contributes only
-- log H plus a constant depending on the two fixed offsets.
def scaledRadius (r H : ℕ → ℝ) (c : ℝ) (j : ℕ) : ℝ :=
  r j + c / H j

theorem scaledRadius_tendsto (r H : ℕ → ℝ)
    (hr : Tendsto r atTop atTop) (hH : Tendsto H atTop atTop)
    (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (scaledRadius r H c) atTop atTop := by
  apply tendsto_atTop_mono' _ _ hr
  filter_upwards [hH.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
  change r j ≤ r j + c / H j
  linarith [div_nonneg hc (by linarith : 0 ≤ H j)]

theorem scaledRadius_ordered (r H : ℕ → ℝ) (hH : Tendsto H atTop atTop)
    (c c' : ℝ) (hc : c < c') :
    ∀ᶠ j in atTop, scaledRadius r H c j < scaledRadius r H c' j := by
  filter_upwards [hH.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
  unfold scaledRadius
  have hh : 0 < H j := by linarith
  have hd : c / H j < c' / H j := (div_lt_div_iff_of_pos_right hh).2 hc
  linarith

theorem scaledRadius_log_small (r H : ℕ → ℝ)
    (hr : Tendsto r atTop atTop) (hH : Tendsto H atTop atTop)
    (hlog : (fun j => Real.log (r j)) =o[atTop] H) :
    SeqSmall (scaledRadius r H) H Real.log := by
  intro c hc
  have hconst : (fun _ : ℕ => Real.log 2) =o[atTop] H :=
    (seqSmall_isGrowthClass (scaledRadius r H) H
      (fun a ha => scaledRadius_tendsto r H hr hH a ha.1) hH).const _ c hc
  refine (IsBigO.of_bound 1 ?_).trans_isLittleO (hconst.add hlog)
  filter_upwards [hr.eventually (eventually_ge_atTop (1 : ℝ)),
    hH.eventually (eventually_ge_atTop (1 : ℝ))] with j hj hk
  have h0 : 0 ≤ c / H j := div_nonneg hc.1 (by linarith)
  have h1 : c / H j ≤ 1 := (div_le_iff₀ (by linarith : 0 < H j)).2 (by linarith [hc.2])
  have hl : 1 ≤ scaledRadius r H c j := by unfold scaledRadius; linarith
  have hu : scaledRadius r H c j ≤ 2 * r j := by unfold scaledRadius; linarith
  have hh : Real.log (scaledRadius r H c j) ≤ Real.log 2 + Real.log (r j) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : r j ≠ 0)]
    exact Real.log_le_log (by linarith) hu
  change ‖Real.log (scaledRadius r H c j)‖ ≤ 1 * ‖Real.log 2 + Real.log (r j)‖
  rw [Real.norm_of_nonneg (Real.log_nonneg hl),
    Real.norm_of_nonneg ((Real.log_nonneg hl).trans hh), one_mul]
  exact hh

open scoped Real in
theorem scaledRadius_gap_small (r H : ℕ → ℝ)
    (hr : Tendsto r atTop atTop) (hH : Tendsto H atTop atTop)
    (c c' : ℝ) (hc : c < c') :
    (fun j => log⁺ (scaledRadius r H c' j - scaledRadius r H c j)⁻¹)
      =o[atTop] H := by
  have hlog : (fun j => Real.log (H j)) =o[atTop] H := by
    simpa [Function.comp_def] using Real.isLittleO_log_id_atTop.comp_tendsto hH
  have hconst : (fun _ : ℕ => log⁺ (c' - c)⁻¹) =o[atTop] H :=
    (seqSmall_isGrowthClass (scaledRadius r H) H
      (fun a ha => scaledRadius_tendsto r H hr hH a ha.1) hH).const _ 0 (by norm_num)
  refine (IsBigO.of_bound 1 ?_).trans_isLittleO (hlog.add hconst)
  filter_upwards [hH.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
  have hp : H j ≠ 0 := by linarith
  have hc0 : c' - c ≠ 0 := by linarith
  have he : (scaledRadius r H c' j - scaledRadius r H c j)⁻¹ =
      H j * (c' - c)⁻¹ := by
    unfold scaledRadius
    field_simp [hp, hc0]
    <;> ring
  have hh : log⁺ (scaledRadius r H c' j - scaledRadius r H c j)⁻¹ ≤
      Real.log (H j) + log⁺ (c' - c)⁻¹ := by
    rw [he]
    calc
      _ ≤ log⁺ (H j) + log⁺ (c' - c)⁻¹ := Real.posLog_mul
      _ = _ := by rw [Real.posLog_eq_log (by rwa [abs_of_nonneg (by linarith)])]
  change ‖log⁺ (scaledRadius r H c' j - scaledRadius r H c j)⁻¹‖ ≤
    1 * ‖Real.log (H j) + log⁺ (c' - c)⁻¹‖
  rw [Real.norm_of_nonneg Real.posLog_nonneg,
    Real.norm_of_nonneg (Real.posLog_nonneg.trans hh), one_mul]
  exact hh

theorem scaledRadius_sequentialAlgebroid_deriv_stable (r H : ℕ → ℝ)
    (hr : Tendsto r atTop atTop) (hH : Tendsto H atTop atTop)
    (hlog : (fun j => Real.log (r j)) =o[atTop] H) :
    IsDifferentialSubfield actualAlgebroidDerivation
      (sequentialAlgebroidField (scaledRadius r H) H
        (fun c hc => scaledRadius_tendsto r H hr hH c hc.1) hH) := by
  apply sequentialAlgebroidField_deriv_stable
  · intro c hc c' hc' hcc'
    exact scaledRadius_ordered r H hH c c' hcc'
  · exact scaledRadius_log_small r H hr hH hlog
  · intro c hc c' hc' hcc'
    exact scaledRadius_gap_small r H hr hH c c' hcc'


end

end MalmquistVD

#print axioms MalmquistVD.seqSmall_isGrowthClass
#print axioms MalmquistVD.mem_sequentialMeromorphicField_iff
#print axioms MalmquistVD.sequentialMeromorphicField_relatively_closed
#print axioms ValueDistribution.exists_proximity_logDeriv_le
#print axioms MeromorphicOn.FunctionRing.mem_growthField_of_isAlgebraic
#print axioms MeromorphicOn.FunctionRing.characteristic_le_sum_characteristic_of_monic_eq_zero

#print axioms MalmquistVD.sequentialAlgebroidField_isAlgClosure

#check MalmquistVD.EremenkoTarget

#print axioms MalmquistVD.algClosure_iff_minpoly_coeff_mem
#print axioms MalmquistVD.sequentialAlgebroidField_iff_minpoly_small

#print axioms MalmquistVD.phiAlgebroidField_iff_minpoly_bigO

#print axioms MalmquistVD.phi_mem_implies_sequential_mem
#print axioms MalmquistVD.not_sequential_mem_of_coefficient

#print axioms MalmquistVD.gaussNorm_linear_factor
#print axioms MalmquistVD.gaussNorm_split_product
#print axioms MalmquistVD.gaussNorm_scaled_split_product

#print axioms MalmquistVD.meromorphicLocalValuation
#print axioms MalmquistVD.meromorphicLocalValuation_finite
#print axioms MalmquistVD.meromorphicLocalValuation_representative
#print axioms MalmquistVD.meromorphicLocalValuation_logDeriv

#print axioms MalmquistVD.meromorphicDerivative_rep
#print axioms MalmquistVD.meromorphicDerivative_add
#print axioms MalmquistVD.meromorphicDerivative_mul

#print axioms MalmquistVD.meromorphicDerivation
#print axioms MalmquistVD.meromorphicDerivation_rep

#print axioms MalmquistVD.algebraicCandidate_agrees_finite
#print axioms MalmquistVD.algebraicCandidate_add
#print axioms MalmquistVD.algebraicCandidate_mul
#print axioms MalmquistVD.algebraicExtensionDerivation
#print axioms MalmquistVD.algebraicExtensionDerivation_extends
#print axioms MalmquistVD.actualAlgebroidDerivation_extends

#print axioms MalmquistVD.admissiblePhi_one_bigO

#print axioms MalmquistVD.algebraicExtensionDerivation_unique
#print axioms MalmquistVD.actualAlgebroidDerivation_unique

#print axioms MalmquistVD.valuationFuchsian_restrict_of_place_extension
#print axioms MalmquistVD.valuationFuchsian_isDifferentialSubfield

#print axioms MalmquistVD.rootMaxProduct_ge_one
#print axioms MalmquistVD.log_rootMaxProduct
#print axioms MalmquistVD.log_gaussNorm_split_product
#print axioms MalmquistVD.log_coeff_le_root_log_sum

#print axioms MalmquistVD.valuationSubring_exists_extension
#print axioms MalmquistVD.valuationFuchsian_restrict

#print axioms MalmquistVD.meromorphic_characteristic_deriv_bound
#print axioms MalmquistVD.meromorphic_characteristic_deriv_two_radius

#print axioms MalmquistVD.seqSmall_meromorphic_deriv

#print axioms MalmquistVD.sequentialMeromorphicField_deriv_stable

#print axioms MalmquistVD.actualAlgebroidDerivation_on_merField
#print axioms MalmquistVD.stableMeromorphicSubfield_algClosure_deriv_stable
#print axioms MalmquistVD.sequentialAlgebroidField_deriv_stable

#print axioms MalmquistVD.scaledRadius_tendsto
#print axioms MalmquistVD.scaledRadius_ordered
#print axioms MalmquistVD.scaledRadius_log_small
#print axioms MalmquistVD.scaledRadius_gap_small
#print axioms MalmquistVD.scaledRadius_sequentialAlgebroid_deriv_stable
