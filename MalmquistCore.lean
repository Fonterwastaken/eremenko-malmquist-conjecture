import Mathlib

/- Arithmetic/algebraic fragments of the proposed proof.
   Not a formalization of the Eremenko conjecture.
   This source has NOT been compiled in the current environment. -/
namespace MalmquistCore

-- A monic polynomial cannot have a root whose pole order is larger
-- than the uniform bound on the coefficient pole orders, provided
-- the valuation-minimum condition supplies a competing term.
theorem monic_pole_bound (lam M k : ℚ)
    (hM : 0 ≤ M) (hk : 1 ≤ k) (hl : 0 ≤ lam)
    (hcomp : k * lam ≤ M) : lam ≤ M := by
  have h := mul_le_mul_of_nonneg_right hk hl
  have h' : lam ≤ k * lam := by simpa using h
  exact h'.trans hcomp

-- Numerical part of the dimension-gap argument. Here w = d^(n-1),
-- f = n!, U is the dimension lower bound, C the constraint bound.
theorem dimension_gap (d w f e U C : ℝ)
    (hf : 0 < f) (hw : 1 ≤ w)
    (hd : f * (2 * e + 2) ≤ d)
    (hU : d * w / f ≤ U) (hC : C ≤ 2 * e * w) :
    C + 1 < U := by
  have hw0 : 0 ≤ w := by linarith
  have h1 := mul_le_mul_of_nonneg_right hd hw0
  have h2 : (2 * e + 2) * w ≤ d * w / f := by
    apply (le_div_iff₀ hf).2
    calc
      (2 * e + 2) * w * f = f * (2 * e + 2) * w := by ring
      _ ≤ d * w := h1
  have h3 : 2 * e * w + 2 * w ≤ U := by nlinarith [h2, hU]
  linarith

-- If the finite-dimensional kernel has dimension > 1, it cannot
-- be contained in a subspace of dimension at most one (arithmetic).
theorem kernel_gap (u c rank nullity : ℕ)
    (hRank : rank ≤ c) (hNullity : rank + nullity = u)
    (hGap : c + 1 < u) : 1 < nullity := by omega

-- Exact polynomial identity for the cubic Riccati transformation.
theorem cubic_certificate {F : Type*} [Field F] [CharZero F]
    (a c d q x : F) :
    (a*x^3 + (3*a*q/2)*x^2 + c*x + d)*(2*x+q)
      + (-a*q^3/2+c*q-2*d)*x =
    2*a*(x^2+q*x)^2 + (2*c-a*q^2/2)*(x^2+q*x)+d*q := by
  ring


-- Rank-nullity applied to an actual finite-dimensional cancellation map.
-- This proves the dimension step, not the analytic construction of the map.
theorem cancellation_kernel_dimension
    {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (L : V →ₗ[K] W)
    (h : Module.finrank K W + 1 < Module.finrank K V) :
    1 < Module.finrank K (LinearMap.ker L) := by
  have hr := L.finrank_range_add_finrank_ker
  have hb : Module.finrank K (LinearMap.range L) ≤ Module.finrank K W :=
    (LinearMap.range L).finrank_le
  omega

-- A kernel of dimension > 1 is not contained in any given
-- at-most-one-dimensional subspace (e.g. constant functions).
theorem cancellation_not_all_constants
    {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (L : V →ₗ[K] W) (S : Submodule K V)
    (h : Module.finrank K W + 1 < Module.finrank K V)
    (hS : Module.finrank K S ≤ 1) :
    ¬ LinearMap.ker L ≤ S := by
  intro hle
  have hk := cancellation_kernel_dimension L h
  have hdim := Submodule.finrank_mono hle
  omega

-- Arithmetic certificate for the reduced R15 cancellation bound.
theorem reduced_dimension_gap (d w f m U C : ℝ)
    (hf : 0 < f) (hw : 1 ≤ w)
    (hd : f * (m + 2) ≤ d)
    (hU : d * w / f ≤ U) (hC : C ≤ m * w) :
    C + 1 < U := by
  have hw0 : 0 ≤ w := by linarith
  have h1 := mul_le_mul_of_nonneg_right hd hw0
  have h2 : (m + 2) * w ≤ d * w / f := by
    apply (le_div_iff₀ hf).2
    calc
      (m + 2) * w * f = f * (m + 2) * w := by ring
      _ ≤ d * w := h1
  have h3 : m * w + 2 * w ≤ U := by nlinarith [h2, hU]
  linarith


-- The combinatorial dimension lower bound, now instantiated at
-- the actual binomial coefficient rather than supplied as a hypothesis.
theorem symmetric_space_lower_bound (d n : ℕ) (hd : 1 ≤ d) :
    (d : ℝ)^n / (n.factorial : ℝ) ≤
      ((d + n - 1).choose n : ℝ) := by
  have he : d + n - 1 + 1 - n = d := by omega
  simpa only [he, Nat.cast_pow] using
    (Nat.pow_le_choose (α := ℝ) n (d + n - 1))

end MalmquistCore

#print axioms MalmquistCore.monic_pole_bound
#print axioms MalmquistCore.dimension_gap
#print axioms MalmquistCore.kernel_gap
#print axioms MalmquistCore.cubic_certificate
#print axioms MalmquistCore.cancellation_kernel_dimension
#print axioms MalmquistCore.cancellation_not_all_constants
#print axioms MalmquistCore.reduced_dimension_gap

#print axioms MalmquistCore.symmetric_space_lower_bound
