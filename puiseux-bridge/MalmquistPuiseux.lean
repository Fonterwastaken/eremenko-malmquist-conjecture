import Puiseux.AlgClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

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
