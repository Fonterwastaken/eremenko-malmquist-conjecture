import VD.AlgebraicDependence.GrowthField
import VD.LLD.LogDerivTwoRadius
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Derivation.Basic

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

noncomputable def sequentialAlgebroidField (R : ℝ → ℕ → ℝ) (H : ℕ → ℝ)
    (hR : ∀ c ∈ Set.Ico (0 : ℝ) 1, Tendsto (R c) atTop atTop)
    (hH : Tendsto H atTop atTop) :
    IntermediateField (sequentialMeromorphicField R H hR hH) AlgebroidField :=
  algebraicClosure _ _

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
