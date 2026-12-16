import Puiseux.AlgClosed
import Mathlib.Analysis.Complex.Basic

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

end
end MalmquistPuiseux

#print axioms PuiseuxSeries.isAlgClosed
#print axioms PuiseuxSeries.isAlgClosure
#print axioms PuiseuxSeries.exists_common_index
#print axioms MalmquistPuiseux.complex_local_algebraic_closure
#print axioms MalmquistPuiseux.finite_common_denominator
#print axioms MalmquistPuiseux.every_monic_has_puiseux_root
