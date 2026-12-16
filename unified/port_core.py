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

replace("    apply (mul_le_mul_left hrpos).mp\n    calc", """    by_contra! hn
    have hlt := mul_lt_mul_of_pos_left hn hrpos
    have hsum : T r * (delta + delta) = 2 := by rw [mul_add, hdeltaeq]; norm_num
    linarith"""+ "\n    /- OLD\n    calc")
replace("      _ ≤ T r * (b - r) := hp\n", "      _ ≤ T r * (b - r) := hp -/\n")
replace("  exact ⟨r, hr, (mul_le_mul_right hhalf).mp hbound⟩", """  refine ⟨r, hr, ?_⟩
  by_contra! hn
  have hlt := mul_lt_mul_of_pos_right hn hhalf
  exact (not_lt_of_ge hbound) hlt""")
replace("(add_le_add_left hstep s)", "(by linarith)")
replace("| h n ih =>", "| ind n ih =>", 2)
replace("HahnSeries.coeff_order_ne_zero", "(fun h => fun hz => h (HahnSeries.coeff_order_eq_zero.mp hz))", 3)
replace("HahnSeries.order_mul_of_nonzero", "HahnSeries.order_mul_of_ne_zero")
replace("Polynomial.finset_sum_coeff", "Polynomial.finsetSum_coeff")
replace("  apply mul_le_mul_right'\n  apply v.map_sum_le", "  gcongr\n  apply v.map_sum_le")
replace("exact mul_le_mul_left' hclose _", "gcongr")
replace("PowerSeries.coeff F ", "PowerSeries.coeff (R := F) ", 2)
replace("PowerSeries.C F ", "PowerSeries.C (R := F) ", 3)
replace("PowerSeries.constantCoeff F", "PowerSeries.constantCoeff (R := F)", 2)
Path("MalmquistCorePort.lean").write_text(src)
