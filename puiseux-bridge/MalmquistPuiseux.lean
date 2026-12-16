import Puiseux.AlgClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
R46: independently pinned Puiseux bridge. It imports the actual Newton–Puiseux
theorem of Dean Cureton (Apache-2.0), not an assumed axiom. It is intentionally
built using the upstream toolchain, independently of ProjectVD and the old core.
-/

namespace MalmquistPuiseux

noncomputable section

theorem complex_local_algebraic_closure :
    IsAlgClosure (LaurentSeries ℂ) (PuiseuxSeries ℂ) :=
  inferInstance

theorem finite_common_denominator (s : Finset (HahnSeries ℚ ℂ))
    (hs : ∀ x ∈ s, x ∈ PuiseuxSeries.subfield ℂ) :
    ∃ N : ℕ+, ∀ x ∈ s, x ∈ (LaurentSeries.toHahn ℂ N).fieldRange :=
  PuiseuxSeries.exists_common_index ℂ s hs

theorem every_monic_has_puiseux_root (p : Polynomial (LaurentSeries ℂ))
    (hp : p.Monic) (hd : 1 ≤ p.natDegree) :
    ∃ x ∈ PuiseuxSeries.subfield ℂ,
      (p.map (LaurentSeries.toHahn ℂ 1)).eval x = 0 :=
  PuiseuxSeries.exists_root_mem_subfield 1 hp hd


-- Every algebraic extension of the local germ field admits an
-- embedding into the genuine Puiseux field. No chosen embedding
-- or global analytic covering is assumed.
theorem local_extension_embeds (E : Type*) [Field E]
    [Algebra (LaurentSeries ℂ) E]
    [Algebra.IsAlgebraic (LaurentSeries ℂ) E] :
    Nonempty (E →ₐ[LaurentSeries ℂ] PuiseuxSeries ℂ) :=
  ⟨IsAlgClosed.lift⟩

-- An arbitrary previously fixed coefficient embedding also extends
-- over an algebraic extension; this is the local germ step of R45.
theorem extend_local_coefficient_embedding (B E : Type*) [Field B] [Field E]
    [Algebra (LaurentSeries ℂ) B] [Algebra (LaurentSeries ℂ) E]
    [Algebra B E] [IsScalarTower (LaurentSeries ℂ) B E]
    [Algebra.IsAlgebraic B E] (f : B →ₐ[LaurentSeries ℂ] PuiseuxSeries ℂ) :
    ∃ g : E →ₐ[LaurentSeries ℂ] PuiseuxSeries ℂ, g.domRestrict B = f :=
  IsAlgClosed.surjective_domRestrict_of_isAlgebraic f


-- R80: arbitrary algebraically closed characteristic-zero coefficient
-- fields, rather than only C. The source embedding may be any ring
-- embedding, so no additional algebra structures on the Puiseux
-- field are presumed.
theorem extend_ring_embedding_to_puiseux
    {F K E : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    [Field K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
    (f : K →+* PuiseuxSeries F) :
    ∃ g : E →+* PuiseuxSeries F,
      ∀ a : K, g (algebraMap K E a) = f a := by
  letI : Algebra K (PuiseuxSeries F) := f.toAlgebra
  let g : E →ₐ[K] PuiseuxSeries F := IsAlgClosed.lift
  exact ⟨g.toRingHom, fun a => g.commutes a⟩

-- A place already realized by a Puiseux embedding extends over
-- every algebraic field extension. This is the actual comap of
-- a valuation subring, not a postulated place-extension axiom.
theorem extend_realized_place
    {F K E : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    [Field K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
    (f : K →+* PuiseuxSeries F) (W : ValuationSubring (PuiseuxSeries F)) :
    ∃ V : ValuationSubring E,
      V.comap (algebraMap K E) = W.comap f := by
  obtain ⟨g, hg⟩ := extend_ring_embedding_to_puiseux (E := E) f
  refine ⟨W.comap g, ?_⟩
  rw [ValuationSubring.comap_comap]
  have h : g.comp (algebraMap K E) = f := by
    ext a
    exact hg a
  rw [h]

noncomputable def puiseuxOrderRing (F : Type*) [Field F] :
    ValuationSubring (PuiseuxSeries F) :=
  ((HahnSeries.addVal ℚ F).toValuation).valuationSubring.comap
    (PuiseuxSeries.subfield F).subtype

theorem extend_puiseux_order_place
    {F K E : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    [Field K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
    (f : K →+* PuiseuxSeries F) :
    ∃ V : ValuationSubring E,
      V.comap (algebraMap K E) = (puiseuxOrderRing F).comap f :=
  extend_realized_place f (puiseuxOrderRing F)

end
end MalmquistPuiseux

#print axioms PuiseuxSeries.isAlgClosed
#print axioms PuiseuxSeries.isAlgClosure
#print axioms PuiseuxSeries.exists_common_index
#print axioms MalmquistPuiseux.complex_local_algebraic_closure
#print axioms MalmquistPuiseux.finite_common_denominator
#print axioms MalmquistPuiseux.every_monic_has_puiseux_root

#print axioms MalmquistPuiseux.local_extension_embeds
#print axioms MalmquistPuiseux.extend_local_coefficient_embedding

#print axioms MalmquistPuiseux.extend_ring_embedding_to_puiseux
#print axioms MalmquistPuiseux.extend_realized_place
#print axioms MalmquistPuiseux.puiseuxOrderRing
#print axioms MalmquistPuiseux.extend_puiseux_order_place
