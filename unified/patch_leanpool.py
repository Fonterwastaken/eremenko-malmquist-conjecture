"""Local API compatibility edits to the immutable LeanPool checkout.

These are explicit projection-name and theorem-alias migrations. No source
proof is replaced by an assumption, and the original upstream is not edited.
The workflow builds the patched sources and audits transitive axioms.
"""
from pathlib import Path

root = Path(".lake/packages/lean-pool")
patches = {
    "LeanPool/Puiseux/AlgClosed.lean": [
        ("exact (r.coeff i).2)", "exact (r.coeff i).property)"),
    ],
    "LeanPool/RiemannRochFunctionFields/FundamentalIdentity.lean": [
        ("have : q.1.IsMaximal := IsMaximal.of_liesOver_isMaximal q.1 p",
         "have : q.val.IsMaximal := IsMaximal.of_liesOver_isMaximal q.val p"),
        ("rw [ramificationIdx'_eq_ramificationIdx p q.1 hp0]",
         "rw [ramificationIdx'_eq_ramificationIdx p q.val hp0]"),
    ],
    "LeanPool/RiemannRochFunctionFields/Place.lean": [
        ("zero_lt_iff.mpr hmap_ne", "pos_iff_ne_zero.mpr hmap_ne"),
    ],
}
for filename, edits in patches.items():
    path = root / filename
    source = path.read_text()
    for before, after in edits:
        assert source.count(before) == 1, (filename, before)
        source = source.replace(before, after)
    path.write_text(source)
    print("Migrated", filename)
