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

end MalmquistCore