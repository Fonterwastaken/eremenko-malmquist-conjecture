import Mathlib

/- Arithmetic/algebraic fragments of the proposed proof.
   Not a formalization of the Eremenko conjecture.
   Verification is commit-specific; see public CI and AUDIT.md. -/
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


-- The good-radius lemma used in the sequential small-field construction.
-- Unlike the earlier arithmetic certificates, this uses the actual
-- compactness theorem for a continuous real function.
theorem good_radius (T : ℝ → ℝ) (hT : Continuous T) (s : ℝ)
    (hpos : ∀ t ≥ s, 0 < T t) :
    ∃ r ∈ Set.Icc s (s + 2 / T s),
      T (r + 1 / T r) ≤ 2 * T r := by
  let b := s + 2 / T s
  have hspos := hpos s le_rfl
  have hsb : s ≤ b := by
    dsimp [b]
    linarith [div_pos (by norm_num : (0 : ℝ) < 2) hspos]
  have hne : (Set.Icc s b).Nonempty := ⟨s, le_rfl, hsb⟩
  have hc : Continuous (fun t : ℝ => T t * (b - t)) :=
    hT.mul (continuous_const.sub continuous_id)
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMaxOn hne hc.continuousOn
  have hmax := isMaxOn_iff.mp hm
  have hss : s ∈ Set.Icc s b := ⟨le_rfl, hsb⟩
  have hstart : T s * (b - s) = 2 := by
    dsimp [b]
    field_simp [ne_of_gt hspos]
    <;> ring
  have hp : 2 ≤ T r * (b - r) := by
    rw [← hstart]
    exact hmax s hss
  have hrpos := hpos r hr.1
  let delta := 1 / T r
  have hdelta : 0 < delta := by
    dsimp [delta]
    exact div_pos zero_lt_one hrpos
  have hdeltaeq : T r * delta = 1 := by
    dsimp [delta]
    field_simp [ne_of_gt hrpos]
  have hdelta2 : delta + delta ≤ b - r := by
    apply (mul_le_mul_left hrpos).mp
    calc
      T r * (delta + delta) = 2 := by rw [mul_add, hdeltaeq]; norm_num
      _ ≤ T r * (b - r) := hp
  have hmem : r + delta ∈ Set.Icc s b :=
    ⟨by linarith [hr.1], by linarith⟩
  have hhalf : 0 < b - (r + delta) := by linarith
  have hscale : b - r ≤ 2 * (b - (r + delta)) := by linarith
  have hbound :
      T (r + delta) * (b - (r + delta)) ≤
        (2 * T r) * (b - (r + delta)) := by
    calc
      _ ≤ T r * (b - r) := hmax (r + delta) hmem
      _ ≤ _ := by
        calc
          T r * (b - r) ≤ T r * (2 * (b - (r + delta))) :=
            mul_le_mul_of_nonneg_left hscale hrpos.le
          _ = _ := by ring
  exact ⟨r, hr, (mul_le_mul_right hhalf).mp hbound⟩

-- A nontrivial cyclic character forces its invariant coefficient to vanish.
-- The analytic identification of Laurent coefficients is separate.
theorem invariant_coefficient_zero {F : Type*} [Field F]
    (a zetaPower : F) (hinv : a * zetaPower = a)
    (hneq : zetaPower ≠ 1) : a = 0 := by
  by_contra ha
  apply hneq
  apply mul_left_cancel₀ ha
  simpa using hinv

-- A whole family of such coefficients, with no restriction on its size.
theorem invariant_family_support {F I : Type*} [Field F]
    (a char : I → F) (hinv : ∀ i, a i * char i = a i) :
    ∀ i, a i ≠ 0 → char i = 1 := by
  intro i hi
  by_contra hn
  exact hi (invariant_coefficient_zero (a i) (char i) (hinv i) hn)


-- Transfer the initial large ratio to a good radius using exactly
-- the one-step growth restriction on phi.
theorem good_radius_transfer (T phi : ℝ → ℝ) (s C : ℝ)
    (hT : Continuous T) (hpos : ∀ t ≥ s, 0 < T t)
    (hmonoT : Monotone T) (hmonoPhi : Monotone phi)
    (hphi : 0 < phi s)
    (hlarge : 2 * phi s ≤ T s)
    (hgrowth : phi (s + 1 / phi s) ≤ C * phi s) :
    ∃ r ∈ Set.Icc s (s + 2 / T s),
      T s ≤ T r ∧ phi r ≤ C * phi s ∧
        T (r + 1 / T r) ≤ 2 * T r := by
  obtain ⟨r, hr, hgood⟩ := good_radius T hT s hpos
  have hstep : 2 / T s ≤ 1 / phi s := by
    apply (div_le_div_iff₀ (hpos s le_rfl) hphi).2
    simpa using hlarge
  have hle : r ≤ s + 1 / phi s := hr.2.trans (add_le_add_left hstep s)
  exact ⟨r, hr, hmonoT hr.1, (hmonoPhi hle).trans hgrowth, hgood⟩

open scoped BigOperators

-- A genuine valuation lemma: a leading monic term in a polynomial
-- equation must have a competing term of at least its valuation.
-- Valuation here uses Mathlib's multiplicative convention (large =
-- larger pole), not the additive order convention in the paper.
theorem monic_competing_term {R G : Type*} [Ring R]
    [LinearOrderedCommMonoidWithZero G] (v : Valuation R G)
    (a : ℕ → R) (x : R) (n : ℕ)
    (hx : v (x ^ n) ≠ 0)
    (hpoly : x ^ n + ∑ i ∈ Finset.range n, a i * x ^ i = 0) :
    ∃ i < n, v (x ^ n) ≤ v (a i * x ^ i) := by
  classical
  by_contra hn
  have hlt : v (∑ i ∈ Finset.range n, a i * x ^ i) < v (x ^ n) := by
    apply v.map_sum_lt hx
    intro i hi
    exact lt_of_not_ge (fun h => hn ⟨i, Finset.mem_range.mp hi, h⟩)
  have heq := v.map_add_eq_of_lt_left hlt
  rw [hpoly, v.map_zero] at heq
  exact hx heq.symm


-- Actual differential-field algebra, not a surrogate arithmetic statement:
-- automorphisms of a separable differential algebra commute with D.
theorem differential_automorphism_commutes
    {B E : Type*} [Field B] [Field E]
    [Differential B] [Differential E] [Algebra B E]
    [DifferentialAlgebra B E] [Algebra.IsSeparable B E]
    (sigma : E ≃ₐ[B] E) (x : E) :
    sigma (Differential.deriv x) = Differential.deriv (sigma x) :=
  Differential.algEquiv_deriv' sigma x

-- In particular, the actual intermediate field of fixed points is
-- stable under the differential structure on E.
theorem differential_fixedField_stable
    {B E : Type*} [Field B] [Field E]
    [Differential B] [Differential E] [Algebra B E]
    [DifferentialAlgebra B E] [Algebra.IsSeparable B E]
    (G : Subgroup (E ≃ₐ[B] E)) (x : E)
    (hx : x ∈ IntermediateField.fixedField G) :
    Differential.deriv x ∈ IntermediateField.fixedField G := by
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  intro sigma hs
  rw [differential_automorphism_commutes sigma x, hx sigma hs]


-- Discrete valuation descent in a D-stable ring: if the local polar
-- expansion lowers every nonzero order not divisible by e by e,
-- all orders in the stable ring must be divisible by e.
-- The local Laurent expansion establishing hstep is separate.
theorem stable_ring_orders_divisible
    {F : Type*} [Field F] (R : Subring F) (D : F → F)
    (ord : F → ℤ) (e : ℤ) (he : 0 < e)
    (hstable : ∀ x ∈ R, D x ∈ R)
    (hnonneg : ∀ x ∈ R, x ≠ 0 → 0 ≤ ord x)
    (hstep : ∀ x ∈ R, x ≠ 0 → ¬ e ∣ ord x →
      D x ≠ 0 ∧ ord (D x) = ord x - e) :
    ∀ x ∈ R, x ≠ 0 → e ∣ ord x := by
  have aux : ∀ n : ℕ, ∀ y ∈ R, y ≠ 0 →
      ord y = (n : ℤ) → e ∣ ord y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y hy hyn ho
      by_contra hnd
      obtain ⟨hdn, hdo⟩ := hstep y hy hyn hnd
      have hDy := hstable y hy
      have h0 := hnonneg (D y) hDy hdn
      have heq : (Int.toNat (ord (D y)) : ℤ) = ord (D y) :=
        Int.toNat_of_nonneg h0
      have hlt : Int.toNat (ord (D y)) < n := by omega
      have hdvd := ih _ hlt (D y) hDy hdn heq.symm
      apply hnd
      have ha : e ∣ ord (D y) + e := dvd_add hdvd (dvd_refl e)
      convert ha using 1 <;> omega
  intro x hx hxn
  exact aux (Int.toNat (ord x)) x hx hxn
    (Int.toNat_of_nonneg (hnonneg x hx hxn)).symm

-- A uniformizer in the fraction field supplies a difference of orders
-- equal to one, contradicting polar lowering with e >= 2.
theorem no_polar_stable_ring
    {F : Type*} [Field F] (R : Subring F) (D : F → F)
    (ord : F → ℤ) (e : ℤ) (he : 2 ≤ e)
    (hstable : ∀ x ∈ R, D x ∈ R)
    (hnonneg : ∀ x ∈ R, x ≠ 0 → 0 ≤ ord x)
    (hstep : ∀ x ∈ R, x ≠ 0 → ¬ e ∣ ord x →
      D x ≠ 0 ∧ ord (D x) = ord x - e)
    (a b : F) (ha : a ∈ R) (hb : b ∈ R)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hdiff : ord a - ord b = 1) : False := by
  have hpos : 0 < e := by omega
  have hda := stable_ring_orders_divisible R D ord e hpos hstable hnonneg hstep a ha ha0
  have hdb := stable_ring_orders_divisible R D ord e hpos hstable hnonneg hstep b hb hb0
  have h : e ∣ (1 : ℤ) := by
    rw [← hdiff]
    exact dvd_sub hda hdb
  obtain ⟨k, hk⟩ := h
  by_cases hk0 : k ≤ 0
  · have hm := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ e) hk0
    omega
  · have hk1 : 1 ≤ k := by omega
    have hm := mul_le_mul_of_nonneg_left hk1 (by omega : 0 ≤ e)
    rw [mul_one] at hm
    omega


-- The local Laurent-series calculation underlying R25.
-- The operator uses the actual Mathlib Laurent series and Hasse derivative.
private theorem series_order_eq_of_coeff {F : Type*} [Field F]
    (f : LaurentSeries F) (n : ℤ)
    (hn : f.coeff n ≠ 0) (hb : ∀ i < n, f.coeff i = 0) :
    f.order = n := by
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn)
  by_contra! h
  exact (HahnSeries.coeff_order_ne_zero
    (HahnSeries.ne_zero_of_coeff_ne_zero hn)) (hb _ h)

theorem laurent_derivative_order {F : Type*} [Field F] [CharZero F]
    (f : LaurentSeries F) (hf : f ≠ 0) (hm : f.order ≠ 0) :
    LaurentSeries.derivative F f ≠ 0 ∧
      (LaurentSeries.derivative F f).order = f.order - 1 := by
  have hc : (LaurentSeries.derivative F f).coeff (f.order - 1) ≠ 0 := by
    rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
      Nat.cast_one, sub_add_cancel, Ring.choose_one_right, zsmul_eq_mul]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hm)
      (HahnSeries.coeff_order_ne_zero hf)
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero hc,
    series_order_eq_of_coeff _ _ hc ?_⟩
  intro i hi
  have hi' : i + 1 < f.order := by omega
  simp [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
    HahnSeries.coeff_eq_zero_of_lt_order hi']

noncomputable def polarOperator {F : Type*} [Field F]
    (D : F →+ F) (a f : LaurentSeries F) : LaurentSeries F :=
  f.map D + a * LaurentSeries.derivative F f

theorem polar_laurent_order {F : Type*} [Field F] [CharZero F]
    (D : F →+ F) (a f : LaurentSeries F) (e : ℤ)
    (he : 0 < e) (ha : a ≠ 0) (haord : a.order = 1 - e)
    (hf : f ≠ 0) (hm : f.order ≠ 0) :
    polarOperator D a f ≠ 0 ∧
      (polarOperator D a f).order = f.order - e := by
  obtain ⟨hd0, hdo⟩ := laurent_derivative_order f hf hm
  let p : LaurentSeries F := a * LaurentSeries.derivative F f
  have hp0 : p ≠ 0 := mul_ne_zero ha hd0
  have hpo : p.order = f.order - e := by
    change (a * LaurentSeries.derivative F f).order = f.order - e
    rw [HahnSeries.order_mul_of_nonzero
      (mul_ne_zero (HahnSeries.leadingCoeff_ne_iff.mpr ha)
        (HahnSeries.leadingCoeff_ne_iff.mpr hd0)), haord, hdo]
    omega
  have hm' : f.order - e < f.order := by omega
  have hcz : (f.map D).coeff (f.order - e) = 0 := by
    simp [HahnSeries.map, HahnSeries.coeff_eq_zero_of_lt_order hm']
  have hc : (polarOperator D a f).coeff (f.order - e) ≠ 0 := by
    change (f.map D + p).coeff (f.order - e) ≠ 0
    rw [HahnSeries.coeff_add, hcz, zero_add, ← hpo]
    exact HahnSeries.coeff_order_ne_zero hp0
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero hc,
    series_order_eq_of_coeff _ _ hc ?_⟩
  intro i hi
  have hif : i < f.order := by omega
  have hip : i < p.order := by omega
  change (f.map D + p).coeff i = 0
  rw [HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order hip]
  simp [HahnSeries.map, HahnSeries.coeff_eq_zero_of_lt_order hif]

-- A concrete Laurent-series version of the stable-ring obstruction:
-- unlike no_polar_stable_ring it derives the order drop from the series.
theorem no_polar_laurent_subring {F : Type*} [Field F] [CharZero F]
    (R : Subring (LaurentSeries F)) (D : F →+ F) (a : LaurentSeries F)
    (e : ℤ) (he : 2 ≤ e) (ha : a ≠ 0) (haord : a.order = 1 - e)
    (hstable : ∀ f ∈ R, polarOperator D a f ∈ R)
    (hnonneg : ∀ f ∈ R, f ≠ 0 → 0 ≤ f.order)
    (x y : LaurentSeries F) (hx : x ∈ R) (hy : y ∈ R)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hdiff : x.order - y.order = 1) :
    False := by
  apply no_polar_stable_ring R (polarOperator D a) HahnSeries.order e he
    hstable hnonneg _ x y hx hy hx0 hy0 hdiff
  intro f hf hf0 hnd
  have hm : f.order ≠ 0 := by
    intro hz
    exact hnd (hz.symm ▸ dvd_zero e)
  exact polar_laurent_order D a f e (by omega) ha haord hf0 hm


-- R34: algebraic part of the small differential field construction.
-- The field is the genuine relative algebraic closure, not an abstract
-- predicate assumed to be stable.
theorem algebraic_derivative_formula
    {B E : Type*} [Field B] [Field E] [CharZero B]
    [Differential B] [Differential E] [Algebra B E]
    [DifferentialAlgebra B E] (x : E) (hx : IsIntegral B x) :
    Differential.deriv x =
      -Polynomial.aeval x (Differential.mapCoeffs (minpoly B x)) /
        Polynomial.aeval x (Polynomial.derivative (minpoly B x)) := by
  have hn : Polynomial.aeval x (Polynomial.derivative (minpoly B x)) ≠ 0 :=
    (minpoly.irreducible hx).separable.aeval_derivative_ne_zero (minpoly.aeval B x)
  have he := Differential.deriv_aeval_eq x (minpoly B x)
  rw [minpoly.aeval, map_zero] at he
  apply (eq_div_iff hn).2
  linear_combination -he

theorem relative_algClosure_deriv_stable
    {B E : Type*} [Field B] [Field E] [CharZero B]
    [Differential B] [Differential E] [Algebra B E]
    [DifferentialAlgebra B E] (x : E)
    (hx : x ∈ algebraicClosure B E) :
    Differential.deriv x ∈ algebraicClosure B E := by
  let y : algebraicClosure B E := ⟨x, hx⟩
  have hm (p : Polynomial B) : Polynomial.aeval x p ∈ algebraicClosure B E := by
    change Polynomial.aeval (y : E) p ∈ algebraicClosure B E
    rw [IntermediateField.aeval_coe]
    exact (Polynomial.aeval y p).property
  rw [algebraic_derivative_formula x (mem_algebraicClosure_iff'.mp hx)]
  exact div_mem (neg_mem (hm _)) (hm _)

-- If all minimal-polynomial coefficients lift to a smaller field, the
-- algebraic element itself is algebraic over that field.
theorem integral_of_minpoly_coeff_lift
    {B F E : Type*} [Field B] [Field F] [Field E]
    [Algebra B F] [Algebra F E] [Algebra B E] [IsScalarTower B F E]
    (x : E) (hx : IsIntegral F x)
    (hcoeff : ∀ i : ℕ, (minpoly F x).coeff i ∈ Set.range (algebraMap B F)) :
    IsIntegral B x := by
  have hl : minpoly F x ∈ Polynomial.lifts (algebraMap B F) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 hcoeff
  obtain ⟨p, hp, _, hmon⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hl (minpoly.monic hx)
  refine ⟨p, hmon, ?_⟩
  change Polynomial.aeval x p = 0
  rw [← Polynomial.aeval_map_algebraMap F x p, hp, minpoly.aeval]


-- R35: exact dimension gap for the full, nonsymmetric polynomial space.
-- J is the number of ordered cycle placements, m the pole order.
theorem ordered_cycle_dimension_gap (d n e J m : ℕ)
    (he : 2 ≤ e) (hen : e ≤ n) (hd : J * e * m + 2 ≤ d) :
    J * e * m * (d - 1) * d^(n-e) + 1 < d^n := by
  have hdpos : 0 < d := by omega
  have hexp : n-e+1 ≤ n-1 := by omega
  have hpow : d^(n-e+1) ≤ d^(n-1) :=
    Nat.pow_le_pow_right hdpos hexp
  have hc : J*e*m*(d-1)*d^(n-e) ≤ J*e*m*d^(n-1) := by
    calc
      _ ≤ J*e*m*d*d^(n-e) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le d 1))
      _ = J*e*m*d^(n-e+1) := by rw [pow_succ]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hpow
  have hu : (J*e*m+2)*d^(n-1) ≤ d^n := by
    calc
      _ ≤ d*d^(n-1) := Nat.mul_le_mul_right _ hd
      _ = d^(n-1+1) := by rw [pow_succ]; ac_rfl
      _ = _ := by congr 1 <;> omega
  rw [Nat.add_mul] at hu
  have hw : 0 < d^(n-1) := pow_pos hdpos _
  omega

-- Finite polynomial coefficient arrays with per-variable degree < d
-- have d^n coefficients. Use actual vector spaces and a linear map,
-- not merely a postulated inequality of dimensions.
theorem ordered_cycle_kernel
    {K : Type*} [Field K] (d n e J m : ℕ)
    (he : 2 ≤ e) (hen : e ≤ n) (hd : J * e * m + 2 ≤ d)
    (L : ((Fin n → Fin d) → K) →ₗ[K]
      (Fin (J * e * m * (d - 1) * d^(n-e)) → K)) :
    1 < Module.finrank K (LinearMap.ker L) := by
  apply cancellation_kernel_dimension
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fun] using
    ordered_cycle_dimension_gap d n e J m he hen hd


-- R38: scalar cancellation of a complete cyclic orbit, valid for
-- arbitrary positive and negative Laurent exponents.
theorem cyclic_geometric_sum_zero {F : Type*} [Field F]
    (w : F) (e : ℕ) (hw : w ^ e = 1) (hne : w ≠ 1) :
    (∑ j ∈ Finset.range e, w ^ j) = 0 := by
  have h := geom_sum_mul w e
  rw [hw, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)

theorem primitive_root_trace_coeff_zero {F : Type*} [Field F]
    {zeta : F} {e : ℕ} (hroot : IsPrimitiveRoot zeta e)
    (he : e ≠ 0) (nu : ℤ) (a : F)
    (hvanish : (e : ℤ) ∣ nu → a = 0) :
    (∑ j ∈ Finset.range e, a * (zeta ^ nu) ^ j) = 0 := by
  rw [← Finset.mul_sum]
  by_cases hd : (e : ℤ) ∣ nu
  · rw [hvanish hd, zero_mul]
  · have hn : zeta ^ nu ≠ 1 := fun h =>
      hd ((hroot.zpow_eq_one_iff_dvd nu).mp h)
    have hz : zeta ≠ 0 := hroot.ne_zero he
    have hw : (zeta ^ nu) ^ e = 1 := by
      calc
        (zeta ^ nu) ^ e = (zeta ^ nu) ^ (e : ℤ) := by simp
        _ = zeta ^ (nu * (e : ℤ)) := by rw [zpow_mul]
        _ = zeta ^ ((e : ℤ) * nu) := by rw [mul_comm nu]
        _ = (zeta ^ (e : ℤ)) ^ nu := by rw [zpow_mul]
        _ = 1 := by rw [hroot.zpow_eq_one, one_zpow]
    rw [cyclic_geometric_sum_zero _ _ hw hn, mul_zero]

-- R38: the exact Riemann--Roch dimension estimate for trace cancellation.
-- The domain V is to be instantiated with L(kP); the geometric
-- identification and the construction of its Laurent coefficient map
-- remain separate proof obligations.
theorem trace_cancellation_kernel {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (k e g : ℕ) (he : 2 ≤ e) (hk : 2*g + 2 ≤ k)
    (hdim : Module.finrank F V = k + 1 - g)
    (L : V →ₗ[F] (Fin (k/e) → F)) :
    1 < Module.finrank F (LinearMap.ker L) := by
  apply cancellation_kernel_dimension
  rw [Module.finrank_fin_fun, hdim]
  have hdiv : k/e ≤ k/2 := Nat.div_le_div_left he (by omega)
  omega


-- R39: the actual Vandermonde system that separates the leading jets.
theorem vandermonde_moments_zero {F : Type*} [Field F]
    {n : ℕ} (a c : Fin n → F) (ha : Function.Injective a)
    (h : ∀ j : Fin n, ∑ i : Fin n, c i * a i ^ (j : ℕ) = 0) :
    c = 0 := by
  have hd : (Matrix.vandermonde a).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr ha
  have hu : IsUnit (Matrix.vandermonde a) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  apply (Matrix.vecMul_injective_iff_isUnit.mpr hu)
  funext j
  simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply] using h j

-- A relation between actual polynomial powers of distinct linear forms
-- has zero coefficients once the degree is large enough.
theorem affine_power_relation_zero {F : Type*} [Field F] [CharZero F]
    {n d : ℕ} (a c : Fin n → F) (ha : Function.Injective a)
    (hdeg : n ≤ d + 1)
    (h : (∑ i : Fin n, Polynomial.C (c i) *
      (Polynomial.X + Polynomial.C (a i)) ^ d : Polynomial F) = 0) :
    c = 0 := by
  apply vandermonde_moments_zero a c ha
  intro j
  have hj : (j : ℕ) ≤ d := by omega
  have hc := congrArg (fun p : Polynomial F => p.coeff (d - (j : ℕ))) h
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_C_pow, Polynomial.coeff_zero] at hc
  have hsub : d - (d - (j : ℕ)) = (j : ℕ) := by omega
  simp only [hsub, ← mul_assoc, ← Finset.sum_mul] at hc
  have hchoose : (d.choose (d - (j : ℕ)) : F) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : d - (j : ℕ) ≤ d)))
  exact (mul_eq_zero.mp hc).resolve_right hchoose

-- The extra b constraints are the vanishing jets at the selected
-- ordinary points. This verifies the actual finite-dimensional
-- rank-nullity step of R39, not existence of those points or RR.
theorem trace_jet_kernel {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (k e g b : ℕ) (he : 2 ≤ e) (hk : 2*(g+b) + 2 ≤ k)
    (hdim : Module.finrank F V = k + 1 - g)
    (L : V →ₗ[F] (Fin (k/e+b) → F)) :
    1 < Module.finrank F (LinearMap.ker L) := by
  apply cancellation_kernel_dimension
  rw [Module.finrank_fin_fun, hdim]
  have hdiv : k/e ≤ k/2 := Nat.div_le_div_left he (by omega)
  omega


-- R41: act on genuine Laurent series by multiplying the coefficient
-- of exponent nu by zeta^nu. The support remains bounded below.
noncomputable def laurentRotate {F : Type*} [Field F]
    (zeta : F) (f : LaurentSeries F) : LaurentSeries F :=
  HahnSeries.ofSuppBddBelow (fun nu : ℤ => f.coeff nu * zeta ^ nu)
    (by
      refine ⟨f.order, ?_⟩
      intro nu hnu
      apply HahnSeries.order_le_of_coeff_ne_zero
      intro hz
      exact hnu (by simp [hz]))

@[simp] theorem laurentRotate_coeff {F : Type*} [Field F]
    (zeta : F) (f : LaurentSeries F) (nu : ℤ) :
    (laurentRotate zeta f).coeff nu = f.coeff nu * zeta ^ nu := rfl

-- The full finite cyclic trace of a Laurent series has no negative
-- coefficients whenever its negative multiples of e vanish.
theorem laurent_cyclic_trace_regular {F : Type*} [Field F]
    {zeta : F} {e : ℕ} (hroot : IsPrimitiveRoot zeta e)
    (he : e ≠ 0) (f : LaurentSeries F)
    (hvanish : ∀ nu : ℤ, nu < 0 → (e : ℤ) ∣ nu → f.coeff nu = 0) :
    0 ≤ (∑ j ∈ Finset.range e, laurentRotate (zeta ^ j) f).order := by
  let u : LaurentSeries F := ∑ j ∈ Finset.range e, laurentRotate (zeta ^ j) f
  change 0 ≤ u.order
  have hc : ∀ nu : ℤ, nu < 0 → u.coeff nu = 0 := by
    intro nu hn
    dsimp only [u]
    rw [HahnSeries.coeff_sum]
    simp only [laurentRotate_coeff]
    have hpow (j : ℕ) : (zeta ^ j) ^ nu = (zeta ^ nu) ^ j := by
      calc
        (zeta ^ j) ^ nu = (zeta ^ (j : ℤ)) ^ nu := by simp
        _ = zeta ^ ((j : ℤ) * nu) := by rw [zpow_mul]
        _ = zeta ^ (nu * (j : ℤ)) := by rw [mul_comm (j : ℤ)]
        _ = (zeta ^ nu) ^ (j : ℤ) := by rw [zpow_mul]
        _ = (zeta ^ nu) ^ j := by simp
    simp only [hpow]
    exact primitive_root_trace_coeff_zero hroot he nu (f.coeff nu) (hvanish nu hn)
  by_contra! h
  have hu : u ≠ 0 := by
    intro hz
    rw [hz, HahnSeries.order_zero] at h
    exact (lt_irrefl 0) h
  exact HahnSeries.coeff_order_ne_zero hu (hc _ h)


-- R44: the actual triangular coefficient recursion for Dh=1,
-- where h=t^e g and Dt=t^(1-e)b(t).  D acts on coefficients.
-- This does not yet identify the recursion with the analytic
-- specialization of a curve or prove the chain rule on that cover.
noncomputable def primitiveCoeff {F : Type*} [Field F]
    (D : F → F) (b : ℕ → F) (e : ℕ) (he : 0 < e) (n : ℕ) : F :=
  ((if n = 0 then 1 else 0) -
    (∑ j : Fin n, b (n - (j : ℕ)) * (((j : ℕ) + e : ℕ) : F) *
      primitiveCoeff D b e he (j : ℕ)) -
    (if h : e ≤ n then D (primitiveCoeff D b e he (n-e)) else 0)) /
    (((n+e : ℕ) : F) * b 0)
termination_by n
decreasing_by
  all_goals first | exact Fin.isLt _ | omega

theorem primitiveCoeff_equation {F : Type*} [Field F] [CharZero F]
    (D : F → F) (b : ℕ → F) (e : ℕ) (he : 0 < e)
    (hb : b 0 ≠ 0) (n : ℕ) :
    primitiveCoeff D b e he n * (((n+e : ℕ) : F) * b 0) =
      (if n = 0 then 1 else 0) -
      (∑ j : Fin n, b (n - (j : ℕ)) * (((j : ℕ) + e : ℕ) : F) *
        primitiveCoeff D b e he (j : ℕ)) -
      (if e ≤ n then D (primitiveCoeff D b e he (n-e)) else 0) := by
  have hn : (((n+e : ℕ) : F) * b 0) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hb
  conv_lhs => rw [primitiveCoeff]
  simp only [dite_eq_ite]
  exact div_mul_cancel₀ _ hn

-- Regularity of every coefficient over one fixed D-stable subring.
-- In the application the subring consists of holomorphic germs at a
-- good base point; the inverses of (n+e)b(0) are units there.
theorem primitiveCoeff_mem_subring {F : Type*} [Field F]
    (D : F → F) (b : ℕ → F) (e : ℕ) (he : 0 < e)
    (R : Subring F)
    (hD : ∀ x ∈ R, D x ∈ R)
    (hb : ∀ n, b n ∈ R)
    (hunit : ∀ n : ℕ, ((((n+e : ℕ) : F) * b 0)⁻¹) ∈ R) :
    ∀ n, primitiveCoeff D b e he n ∈ R := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [primitiveCoeff, div_eq_mul_inv]
    apply R.mul_mem _ (hunit n)
    apply R.sub_mem
    · apply R.sub_mem
      · split_ifs
        · exact R.one_mem
        · exact R.zero_mem
      · apply R.sum_mem
        intro j hj
        exact R.mul_mem (R.mul_mem (hb _) (natCast_mem R _)) (ih _ j.isLt)
    · split_ifs with h
      · exact hD _ (ih _ (by omega))
      · exact R.zero_mem


-- R51: irreducibility under scalar extension identifies the actual
-- minimal polynomial. The preservation of irreducibility under
-- regular scalar extension is a separate geometric/algebraic lemma.
theorem minpoly_map_eq_of_irreducible
    {B J E : Type*} [Field B] [Field J] [Field E]
    [Algebra B J] [Algebra J E] [Algebra B E] [IsScalarTower B J E]
    (x : E) (hx : IsIntegral B x)
    (hirr : Irreducible ((minpoly B x).map (algebraMap B J))) :
    (minpoly B x).map (algebraMap B J) = minpoly J x := by
  apply minpoly.eq_of_irreducible_of_monic hirr
  · rw [Polynomial.aeval_map_algebraMap, minpoly.aeval]
  · exact (minpoly.monic hx).map _

-- The nonconstant witness in R51 is necessarily a coefficient of
-- the genuine minimal polynomial. This is stronger than assuming
-- the existence of a nonconstant member of a descended field.
theorem minpoly_has_nonbase_coefficient
    {B J E : Type*} [Field B] [Field J] [Field E]
    [Algebra B J] [Algebra J E] [Algebra B E] [IsScalarTower B J E]
    (x : E) (hx : IsIntegral J x) (htrans : ¬ IsIntegral B x) :
    ∃ i : ℕ, (minpoly J x).coeff i ∉ Set.range (algebraMap B J) := by
  classical
  by_contra! h
  exact htrans (integral_of_minpoly_coeff_lift x hx h)

-- R51: an actual polynomial descending from two intermediate
-- fields has every coefficient in their intersection.
theorem common_polynomial_coeff_mem_inf
    {B E : Type*} [Field B] [Field E] [Algebra B E]
    (H₁ H₂ : IntermediateField B E)
    (p : Polynomial E) (p₁ : Polynomial H₁) (p₂ : Polynomial H₂)
    (h₁ : p₁.map (algebraMap H₁ E) = p)
    (h₂ : p₂.map (algebraMap H₂ E) = p) (i : ℕ) :
    p.coeff i ∈ H₁ ⊓ H₂ := by
  change p.coeff i ∈ H₁ ∧ p.coeff i ∈ H₂
  constructor
  · rw [← h₁, Polynomial.coeff_map]
    exact (p₁.coeff i).property
  · rw [← h₂, Polynomial.coeff_map]
    exact (p₂.coeff i).property


-- R71: the actual valuation inequality for finite-jet replacement.
-- This is the algebraic estimate used in R62 when W is replaced by
-- the corresponding exact e-th root of the local parameter.
theorem valuation_pow_sub_bound
    {F G : Type*} [Field F] [LinearOrderedCommGroupWithZero G]
    (v : Valuation F G) (x y : F) (c : G) (n : ℕ)
    (hx : v x = c) (hy : v y = c) :
    v (x^n - y^n) ≤ c^(n-1) * v (x-y) := by
  classical
  rw [← geom_sum₂_mul x y n, v.map_mul]
  apply mul_le_mul_right'
  apply v.map_sum_le
  intro i hi
  rw [v.map_mul, map_pow, map_pow, hx, hy, ← pow_add]
  have h : i + (n - 1 - i) = n - 1 := by
    have := Finset.mem_range.mp hi
    omega
  rw [h]

theorem valuation_inverse_power_regular
    {F G : Type*} [Field F] [LinearOrderedCommGroupWithZero G]
    (v : Valuation F G) (x y : F) (c : G) (n : ℕ)
    (hn : 0 < n) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : v x = c) (hy : v y = c)
    (hclose : v (x-y) ≤ c^(n+1)) :
    v ((x⁻¹)^n - (y⁻¹)^n) ≤ 1 := by
  have hc : 0 < c := hx ▸ v.pos_iff.mpr hx0
  have hquot : (x⁻¹)^n - (y⁻¹)^n =
      (y^n - x^n) / (x^n * y^n) := by
    rw [inv_pow, inv_pow]
    field_simp
    <;> ring
  rw [hquot, v.map_div, v.map_mul, map_pow, map_pow, hx, hy]
  apply (div_le_iff₀ (mul_pos (pow_pos hc _) (pow_pos hc _))).2
  rw [one_mul]
  calc
    v (y^n - x^n) ≤ c^(n-1) * v (y-x) :=
      valuation_pow_sub_bound v y x c n hy hx
    _ ≤ c^(n-1) * c^(n+1) := by
      rw [v.map_sub_swap y x]
      exact mul_le_mul_left' hclose _
    _ = c^n * c^n := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega

-- Uniformly over every inverse power through the finite polar jet.
theorem valuation_inverse_jet_regular
    {F G : Type*} [Field F] [LinearOrderedCommGroupWithZero G]
    (v : Valuation F G) (x y : F) (c : G) (k : ℕ)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : v x = c) (hy : v y = c) (hc : c ≤ 1)
    (hclose : v (x-y) ≤ c^(k+1)) :
    ∀ n : ℕ, 0 < n → n ≤ k → v ((x⁻¹)^n - (y⁻¹)^n) ≤ 1 := by
  intro n hn hnk
  apply valuation_inverse_power_regular v x y c n hn hx0 hy0 hx hy
  exact hclose.trans (pow_le_pow_right_of_le_one' hc (by omega))


-- R72: a ring generated by D-stable sets is D-stable. This is the
-- algebraic step in Fuchsian compositum, before the local obstruction.
theorem derivation_stable_subring_closure {E : Type*} [Field E]
    (D : Derivation ℤ E E) (s : Set E)
    (h : ∀ x ∈ s, D x ∈ Subring.closure s) :
    ∀ x ∈ Subring.closure s, D x ∈ Subring.closure s := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero]; exact zero_mem _
  | add x y hx hy ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | neg x hx ih => rw [map_neg]; exact neg_mem ih
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

theorem derivation_stable_subring_sup {E : Type*} [Field E]
    (D : Derivation ℤ E E) (R S : Subring E)
    (hR : ∀ x ∈ R, D x ∈ R) (hS : ∀ x ∈ S, D x ∈ S) :
    ∀ x ∈ R ⊔ S, D x ∈ R ⊔ S := by
  have heq : R ⊔ S = Subring.closure ((R : Set E) ∪ (S : Set E)) := by
    apply le_antisymm
    · apply sup_le
      · intro x hx
        exact Subring.subset_closure (Set.mem_union_left _ hx)
      · intro x hx
        exact Subring.subset_closure (Set.mem_union_right _ hx)
    · apply Subring.closure_le.mpr
      intro x hx
      rcases hx with hx | hx
      · exact (show R ≤ R ⊔ S from le_sup_left) hx
      · exact (show S ≤ R ⊔ S from le_sup_right) hx
  rw [heq]
  apply derivation_stable_subring_closure
  intro x hx
  rcases hx with hx | hx
  · exact Subring.subset_closure (Set.mem_union_left _ (hR x hx))
  · exact Subring.subset_closure (Set.mem_union_right _ (hS x hx))


-- R75: constructive expansion of a split local domain by successive
-- residue extraction. The input describes a uniformizer generating
-- the kernel of the residue map; actual places must supply this data.
structure SplitLocalData (F R : Type*) [Field F] [CommRing R] where
  constant : F →+* R
  residue : R →+* F
  retract : ∀ c : F, residue (constant c) = c
  t : R
  t_ne_zero : t ≠ 0
  residue_t : residue t = 0
  divide_residue_zero : ∀ a : R, residue a = 0 → ∃ b : R, a = t * b

namespace SplitLocalData

variable {F R : Type*} [Field F] [CommRing R] [IsDomain R]
    (d : SplitLocalData F R)

noncomputable def tail (a : R) : R :=
  Classical.choose (d.divide_residue_zero (a - d.constant (d.residue a))
    (by rw [map_sub, d.retract, sub_self]))

theorem decompose (a : R) : a = d.constant (d.residue a) + d.t * d.tail a := by
  have h := Classical.choose_spec (d.divide_residue_zero (a - d.constant (d.residue a))
    (by rw [map_sub, d.retract, sub_self]))
  change a - d.constant (d.residue a) = d.t * d.tail a at h
  linear_combination h

theorem tail_unique (a b : R)
    (h : a = d.constant (d.residue a) + d.t * b) : d.tail a = b := by
  apply mul_left_cancel₀ d.t_ne_zero
  linear_combination h - d.decompose a

theorem tail_constant (c : F) : d.tail (d.constant c) = 0 := by
  apply d.tail_unique
  rw [d.retract, mul_zero, add_zero]

theorem tail_zero : d.tail (0 : R) = 0 := by
  simpa only [map_zero] using d.tail_constant (0 : F)

theorem tail_add (a b : R) : d.tail (a+b) = d.tail a + d.tail b := by
  apply d.tail_unique
  rw [map_add, map_add]
  linear_combination d.decompose a + d.decompose b

theorem tail_constant_mul (c : F) (a : R) :
    d.tail (d.constant c * a) = d.constant c * d.tail a := by
  apply d.tail_unique
  rw [map_mul, d.retract, map_mul]
  linear_combination d.constant c * d.decompose a

theorem tail_mul (a b : R) :
    d.tail (a*b) = d.constant (d.residue a) * d.tail b + d.tail a * b := by
  apply d.tail_unique
  rw [map_mul, map_mul]
  linear_combination b * d.decompose a + d.constant (d.residue a) * d.decompose b

noncomputable def digit : ℕ → R → F
  | 0, a => d.residue a
  | n+1, a => digit n (d.tail a)

theorem digit_add (n : ℕ) (a b : R) :
    d.digit n (a+b) = d.digit n a + d.digit n b := by
  induction n generalizing a b with
  | zero => exact map_add d.residue a b
  | succ n ih =>
    simp only [digit, d.tail_add]
    exact ih _ _

theorem digit_zero (n : ℕ) : d.digit n (0 : R) = 0 := by
  induction n with
  | zero => exact map_zero d.residue
  | succ n ih => simpa only [digit, d.tail_zero] using ih

theorem digit_constant_mul (n : ℕ) (c : F) (a : R) :
    d.digit n (d.constant c * a) = c * d.digit n a := by
  induction n generalizing a with
  | zero => simp [digit, d.retract]
  | succ n ih =>
    simp only [digit, d.tail_constant_mul]
    exact ih _

noncomputable def expansion (a : R) : PowerSeries F :=
  PowerSeries.mk (fun n => d.digit n a)

@[simp] theorem expansion_coeff (a : R) (n : ℕ) :
    PowerSeries.coeff F n (d.expansion a) = d.digit n a :=
  PowerSeries.coeff_mk _ _

theorem expansion_add (a b : R) : d.expansion (a+b) = d.expansion a+d.expansion b := by
  ext n
  rw [map_add, expansion_coeff, expansion_coeff, expansion_coeff]
  exact d.digit_add n a b

theorem expansion_constant (c : F) : d.expansion (d.constant c) = PowerSeries.C F c := by
  ext n
  cases n with
  | zero => simp [expansion_coeff, digit, d.retract]
  | succ n => simp [expansion_coeff, digit, d.tail_constant, d.digit_zero]

theorem expansion_decompose (a : R) :
    d.expansion a = PowerSeries.C F (d.residue a) + PowerSeries.X * d.expansion (d.tail a) := by
  ext n
  cases n with
  | zero =>
    rw [map_add, PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_X_mul, add_zero, expansion_coeff]
    rfl
  | succ n =>
    rw [map_add, PowerSeries.coeff_succ_C, zero_add, PowerSeries.coeff_succ_X_mul,
      expansion_coeff, expansion_coeff]
    rfl

theorem expansion_constantCoeff (a : R) :
    PowerSeries.constantCoeff F (d.expansion a) = d.residue a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, expansion_coeff]
  rfl

theorem expansion_mul (a b : R) : d.expansion (a*b) = d.expansion a * d.expansion b := by
  ext n
  induction n generalizing a b with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, expansion_constantCoeff]
  | succ n ih =>
    rw [d.expansion_decompose a, add_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
    rw [← ih (d.tail a) b]
    simp only [expansion_coeff, digit, d.tail_mul, d.digit_add, d.digit_constant_mul]

noncomputable def expansionHom : R →+* PowerSeries F where
  toFun := d.expansion
  map_zero' := by simpa only [map_zero] using d.expansion_constant (0 : F)
  map_one' := by simpa only [map_one] using d.expansion_constant (1 : F)
  map_add' := d.expansion_add
  map_mul' := d.expansion_mul

theorem expansion_injective
    (hsep : ∀ a : R, (∀ n : ℕ, ∃ b : R, a = d.t^n * b) → a = 0) :
    Function.Injective d.expansionHom := by
  have hdiv : ∀ n : ℕ, ∀ a : R, d.expansion a = 0 → ∃ b : R, a = d.t^n * b := by
    intro n
    induction n with
    | zero =>
      intro a _
      exact ⟨a, by simp⟩
    | succ n ih =>
      intro a ha
      have hr : d.residue a = 0 := by
        have h := congrArg (PowerSeries.constantCoeff F) ha
        simpa only [d.expansion_constantCoeff, map_zero] using h
      have ht : d.expansion (d.tail a) = 0 := by
        ext m
        have h := congrArg (PowerSeries.coeff F (m+1)) ha
        simpa only [expansion_coeff, digit, map_zero] using h
      obtain ⟨b, hb⟩ := ih (d.tail a) ht
      refine ⟨b, ?_⟩
      calc
        a = d.constant (d.residue a) + d.t * d.tail a := d.decompose a
        _ = d.t^(n+1) * b := by rw [hr, map_zero, zero_add, hb, pow_succ]; ring
  intro a b hab
  have hz : d.expansion (a-b) = 0 := by
    change d.expansionHom (a-b) = 0
    rw [map_sub, hab, sub_self]
  exact sub_eq_zero.mp (hsep (a-b) (fun n => hdiv n _ hz))

-- Extend the constructed injective homomorphism to a genuine Laurent
-- field homomorphism, using the universal property of fractions.
noncomputable def laurentEmbedding
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (hsep : ∀ a : R, (∀ n : ℕ, ∃ b : R, a = d.t^n * b) → a = 0) :
    K →+* LaurentSeries F :=
  IsFractionRing.lift (g := (algebraMap (PowerSeries F) (LaurentSeries F)).comp d.expansionHom)
    ((show Function.Injective (algebraMap (PowerSeries F) (LaurentSeries F)) from
      HahnSeries.ofPowerSeries_injective).comp
      (d.expansion_injective hsep))


-- R79: the constructed homomorphism has the actual prescribed
-- uniformizer and constants; this discharges the constant-compatibility
-- hypothesis of the RR coefficient map for compatible local algebras.
theorem tail_uniformizer : d.tail d.t = 1 := by
  apply d.tail_unique
  rw [d.residue_t, map_zero, zero_add, mul_one]

theorem expansion_uniformizer : d.expansion d.t = PowerSeries.X := by
  rw [d.expansion_decompose d.t, d.residue_t, map_zero, zero_add,
    d.tail_uniformizer]
  have h : d.expansion (1 : R) = 1 := d.expansionHom.map_one
  rw [h, mul_one]

theorem laurentEmbedding_on_ring
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (hsep : ∀ a : R, (∀ n : ℕ, ∃ b : R, a = d.t^n * b) → a = 0)
    (a : R) :
    d.laurentEmbedding hsep (algebraMap R K a) =
      algebraMap (PowerSeries F) (LaurentSeries F) (d.expansion a) := by
  unfold laurentEmbedding
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem laurentEmbedding_constant
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (hsep : ∀ a : R, (∀ n : ℕ, ∃ b : R, a = d.t^n * b) → a = 0)
    (c : F) :
    d.laurentEmbedding hsep (algebraMap R K (d.constant c)) =
      (HahnSeries.single 0 c : LaurentSeries F) := by
  rw [d.laurentEmbedding_on_ring hsep, d.expansion_constant]
  change ((PowerSeries.C F c : PowerSeries F) : LaurentSeries F) = _
  rw [PowerSeries.coe_C]
  rfl

theorem laurentEmbedding_uniformizer
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (hsep : ∀ a : R, (∀ n : ℕ, ∃ b : R, a = d.t^n * b) → a = 0) :
    d.laurentEmbedding hsep (algebraMap R K d.t) =
      (HahnSeries.single 1 1 : LaurentSeries F) := by
  rw [d.laurentEmbedding_on_ring hsep, d.expansion_uniformizer]
  exact PowerSeries.coe_X

-- An element with nonzero residue maps to a series of order zero.
-- This is the unit step of valuation compatibility, not an assumed
-- identification of the local completion with a Laurent field.
theorem laurentEmbedding_order_zero_of_residue_ne_zero
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (hsep : ∀ a : R, (∀ n : ℕ, ∃ b : R, a = d.t^n * b) → a = 0)
    (a : R) (ha : d.residue a ≠ 0) :
    (d.laurentEmbedding hsep (algebraMap R K a)).order = 0 := by
  rw [d.laurentEmbedding_on_ring hsep]
  change ((d.expansion a : PowerSeries F) : LaurentSeries F).order = 0
  apply series_order_eq_of_coeff
  · rw [PowerSeries.coeff_coe]
    simpa [expansion_coeff, digit] using ha
  · intro j hj
    rw [PowerSeries.coeff_coe, if_pos hj]

end SplitLocalData


-- R76: instantiate the residue-extraction construction for a
-- genuine DVR, once its residue field is integral over the
-- algebraically closed coefficient field.
noncomputable def splitLocalOfDVR
    (F R : Type*) [Field F] [IsAlgClosed F] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra F R]
    [Algebra.IsIntegral F (IsLocalRing.ResidueField R)]
    (t : R) (ht : Irreducible t) : SplitLocalData F R := by
  let e : F ≃ₐ[F] IsLocalRing.ResidueField R :=
    AlgEquiv.ofBijective (Algebra.ofId F (IsLocalRing.ResidueField R))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
  let rho : R →+* F := e.symm.toRingHom.comp (IsLocalRing.residue R)
  have hres : ∀ a : R, rho a = 0 ↔ a ∈ IsLocalRing.maximalIdeal R := by
    intro a
    change e.symm (IsLocalRing.residue R a) = 0 ↔ _
    rw [← IsLocalRing.residue_eq_zero_iff]
    constructor
    · intro h
      apply e.symm.injective
      simpa only [map_zero] using h
    · intro h
      rw [h, map_zero]
  refine {
    constant := algebraMap F R
    residue := rho
    retract := ?_
    t := t
    t_ne_zero := ht.ne_zero
    residue_t := ?_
    divide_residue_zero := ?_ }
  · intro c
    change e.symm (IsLocalRing.residue R (algebraMap F R c)) = c
    change e.symm (algebraMap F (IsLocalRing.ResidueField R) c) = c
    rw [← e.commutes c, e.symm_apply_apply]
    simp
  · apply (hres t).2
    rw [ht.maximalIdeal_eq]
    exact Ideal.subset_span (by simp)
  · intro a ha
    have hm := (hres a).1 ha
    rw [ht.maximalIdeal_eq] at hm
    exact Ideal.mem_span_singleton.mp hm

theorem dvr_separated_by_uniformizer
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (t : R) (ht : Irreducible t) (a : R)
    (h : ∀ n : ℕ, ∃ b : R, a = t^n * b) : a = 0 := by
  by_contra ha
  obtain ⟨m, u, hm⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha ht
  obtain ⟨b, hb⟩ := h (m+1)
  have hv := (IsDiscreteValuationRing.addVal_le_iff_dvd (R := R)).2
    (show t^(m+1) ∣ a from ⟨b, hb⟩)
  rw [ht.addVal_pow, IsDiscreteValuationRing.addVal_def a u ht m hm] at hv
  have hlt : (m : ℕ∞) < ((m+1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self m
  exact (not_le_of_gt hlt) hv

noncomputable def dvrLaurentEmbedding
    (F R K : Type*) [Field F] [IsAlgClosed F] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra F R]
    [Algebra.IsIntegral F (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (t : R) (ht : Irreducible t) : K →+* LaurentSeries F :=
  (splitLocalOfDVR F R t ht).laurentEmbedding
    (fun a h => dvr_separated_by_uniformizer t ht a h)

end MalmquistCore

#print axioms MalmquistCore.monic_pole_bound
#print axioms MalmquistCore.dimension_gap
#print axioms MalmquistCore.kernel_gap
#print axioms MalmquistCore.cubic_certificate
#print axioms MalmquistCore.cancellation_kernel_dimension
#print axioms MalmquistCore.cancellation_not_all_constants
#print axioms MalmquistCore.reduced_dimension_gap

#print axioms MalmquistCore.symmetric_space_lower_bound

#print axioms MalmquistCore.good_radius
#print axioms MalmquistCore.invariant_coefficient_zero
#print axioms MalmquistCore.invariant_family_support

#print axioms MalmquistCore.good_radius_transfer
#print axioms MalmquistCore.monic_competing_term

#print axioms MalmquistCore.differential_automorphism_commutes
#print axioms MalmquistCore.differential_fixedField_stable

#print axioms MalmquistCore.stable_ring_orders_divisible
#print axioms MalmquistCore.no_polar_stable_ring

#print axioms MalmquistCore.laurent_derivative_order
#print axioms MalmquistCore.polar_laurent_order
#print axioms MalmquistCore.no_polar_laurent_subring

#print axioms MalmquistCore.algebraic_derivative_formula
#print axioms MalmquistCore.relative_algClosure_deriv_stable
#print axioms MalmquistCore.integral_of_minpoly_coeff_lift

#print axioms MalmquistCore.ordered_cycle_dimension_gap
#print axioms MalmquistCore.ordered_cycle_kernel

#print axioms MalmquistCore.cyclic_geometric_sum_zero
#print axioms MalmquistCore.primitive_root_trace_coeff_zero
#print axioms MalmquistCore.trace_cancellation_kernel

#print axioms MalmquistCore.vandermonde_moments_zero
#print axioms MalmquistCore.affine_power_relation_zero
#print axioms MalmquistCore.trace_jet_kernel

#print axioms MalmquistCore.laurentRotate_coeff
#print axioms MalmquistCore.laurent_cyclic_trace_regular

#print axioms MalmquistCore.primitiveCoeff_equation
#print axioms MalmquistCore.primitiveCoeff_mem_subring

#print axioms MalmquistCore.minpoly_map_eq_of_irreducible
#print axioms MalmquistCore.minpoly_has_nonbase_coefficient
#print axioms MalmquistCore.common_polynomial_coeff_mem_inf

#print axioms MalmquistCore.valuation_pow_sub_bound
#print axioms MalmquistCore.valuation_inverse_power_regular
#print axioms MalmquistCore.valuation_inverse_jet_regular

#print axioms MalmquistCore.derivation_stable_subring_closure
#print axioms MalmquistCore.derivation_stable_subring_sup

#print axioms MalmquistCore.SplitLocalData.expansionHom
#print axioms MalmquistCore.SplitLocalData.expansion_injective
#print axioms MalmquistCore.SplitLocalData.laurentEmbedding

#print axioms MalmquistCore.splitLocalOfDVR
#print axioms MalmquistCore.dvr_separated_by_uniformizer
#print axioms MalmquistCore.dvrLaurentEmbedding

#print axioms MalmquistCore.SplitLocalData.expansion_uniformizer
#print axioms MalmquistCore.SplitLocalData.laurentEmbedding_on_ring
#print axioms MalmquistCore.SplitLocalData.laurentEmbedding_constant
#print axioms MalmquistCore.SplitLocalData.laurentEmbedding_uniformizer
#print axioms MalmquistCore.SplitLocalData.laurentEmbedding_order_zero_of_residue_ne_zero
