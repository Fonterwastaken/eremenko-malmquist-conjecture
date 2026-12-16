# R84–R87 — integration and valuation descent checkpoint

16 December 2026. Internal research record, not a referee report.

## Verified changes since R83

At commit 7980bd40, standalone Newton–Puiseux (run 49814357441) and unified local algebra (49814357538) completed successfully. Full integration (49814357324) resolved a single dependency graph, built selected upstream theories, and compiled the three combined bridges. The old core port failed in the next step on Mathlib API migrations. R83 PDF build 49814696529 completed successfully. Earlier green core, RR and ProjectVD runs remain evidence at their own commits, not the current HEAD.

## R84 — core port

The new unified/port_core.py applies explicit, counted source replacements for the pinned Mathlib 4.36 API. These cover the renamed Hahn order lemma, leading-coefficient nonvanishing via the actual coeff_order_eq_zero theorem, renamed polynomial finite-sum coefficient lemma, strong induction constructor names, implicit power-series scalar arguments, and real and valuation inequalities. It preserves the independent old core and does not change any original theorem statement. The unified workflow now runs this port before compilation, retaining axiom checks. The new port is not certified until the actual CI succeeds.

## R85–R87 — theorem-level contributions

R85 implements restriction of stable valuation rings by comap under an explicit place-extension hypothesis. It also proves that the target's Fuchsian property implies differential closure, since the trivial valuation ring is among the quantified rings.

R86 takes logarithms of the genuine split-polynomial Gauss norm identity. For a finite root list, the log of its product of max(1, absolute value) equals the sum of those logs. Every coefficient's log-plus is bounded by the same root-log sum. This is the finite local algebraic ingredient of the root counting comparison. It is not yet a construction of the analytic characteristic or its integrated counting weights.

R87 removes the place-extension hypothesis from R85 by importing Mathlib.RingTheory.Valuation.LocalSubring. The pinned upstream theorem IsLocalRing.exists_factor_valuationRing gives a valuation ring W of an arbitrary target field L and a local hom from the source valuation ring V into W. If x in K is not in V, then x is nonzero and x inverse belongs to V as a nonunit. If f(x) belonged to W, the image of x inverse would be a unit, contradicting reflection of units by the local hom. Therefore W.comap f = V. The formal theorem valuationSubring_exists_extension and its consequence valuationFuchsian_restrict are submitted for verification, with explicit axiom reports. The classical manuscript now uses this standard domination theorem, rather than requiring geometric place extensions for restriction and scalar descent. This is a genuine simplification, not a new valuation theorem.

Upstream pinned source: https://github.com/leanprover-community/mathlib4/blob/82c5177d47b4a5caa92b86edfeb714d9bd940e80/Mathlib/RingTheory/Valuation/LocalSubring.lean

## Remaining dependencies

1. Verify the 4.36 core port and all new bridge declarations in a single build; CI still running at last check.
2. Formalize compositum closure on actual curve places, finite Galois descent, scalar descent and minimal conjugate degree.
3. Formalize existence of the separating jets, the global finite model, the actual polar local differential equation, and cyclic trace cancellation for every good germ.
4. Formalize the algebroid characteristic (local valuation normalization, finite embedding multiplicities, circle integrals, Jensen weights), its comparison with meromorphic minimal coefficients, and the two-radius logarithmic derivative estimate.
5. Formalize sequential differential-field stability, the minimal counterexample construction and the final proximity/counting contradiction.
6. Compile an exact witness of MalmquistVD.EremenkoTarget, audit all its transitive axioms and verify equivalence with the source statement.
7. Independent specialist review, historical priority and attribution/AI disclosure.

The exact final theorem source unified/MalmquistProof.lean is still absent. The release checker must continue to fail closed. No independent review, priority determination or confirmed breakthrough is asserted.

New runs at last check: full integration 49840874961 and VD 49840875073 (R87), paper 49840932901; all in progress. The earlier R82 combined-bridge compilation was successful, but not the complete integration. The source PDF URL could not be freshly fetched through the external search tool during this iteration; the proof target was not changed.
