#!/usr/bin/env python3
"""Port the independently verified core to the pinned 4.36 API.

All edits are explicit and fail closed if the old source changes. The
original core remains available to its own pinned CI.
"""
from pathlib import Path
src = Path("../MalmquistCore.lean").read_text()
def replace(old, new, count=1):
    global src
    assert src.count(old) == count, (old, src.count(old), count)
    src = src.replace(old, new)

replace("""    apply (mul_le_mul_left hrpos).mp
    calc
      T r * (delta + delta) = 2 := by rw [mul_add, hdeltaeq]; norm_num
      _ ≤ T r * (b - r) := hp""", """    by_contra! hn
    have hlt := mul_lt_mul_of_pos_left hn hrpos
    have hsum : T r * (delta + delta) = 2 := by rw [mul_add, hdeltaeq]; norm_num
    linarith""")
replace("  exact ⟨r, hr, (mul_le_mul_right hhalf).mp hbound⟩", """  refine ⟨r, hr, ?_⟩
  by_contra! hn
  have hlt := mul_lt_mul_of_pos_right hn hhalf
  exact (not_lt_of_ge hbound) hlt""")
replace("(add_le_add_left hstep s)", "(by linarith)")
replace("| h n ih =>", "| ind n ih =>", 2)
replace("private theorem series_order_eq_of_coeff", """private theorem port_coeff_order_ne_zero {F : Type*} [Field F]
    {f : LaurentSeries F} (hf : f ≠ 0) : f.coeff f.order ≠ 0 :=
  fun hz => hf (HahnSeries.coeff_order_eq_zero.mp hz)

private theorem series_order_eq_of_coeff""")
replace("HahnSeries.coeff_order_ne_zero", "port_coeff_order_ne_zero", 4)
replace("HahnSeries.order_mul_of_nonzero", "HahnSeries.order_mul_of_ne_zero")
replace("HahnSeries.leadingCoeff_ne_iff", "HahnSeries.leadingCoeff_ne_zero", 2)
replace("Polynomial.finset_sum_coeff", "Polynomial.finsetSum_coeff")
replace("  apply mul_le_mul_right'\n  apply v.map_sum_le", "  refine mul_le_mul_of_nonneg_right ?_ (zero_le)\n  apply v.map_sum_le")
replace("exact mul_le_mul_left' hclose _", "exact mul_le_mul_of_nonneg_left hclose (zero_le)")
replace("PowerSeries.coeff F ", "PowerSeries.coeff (R := F) ", 2)
replace("PowerSeries.C F ", "PowerSeries.C (R := F) ", 3)
replace("PowerSeries.constantCoeff F", "PowerSeries.constantCoeff (R := F)", 2)
Path("MalmquistCorePort.lean").write_text(src)
