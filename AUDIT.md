# Publication gates — R15

This is a research candidate, not an accepted proof. The full theorem is not formalized in Lean. No independent review has taken place. The paper must be read as a proposed argument.

| Gate | State |
| --- | --- |
| Source statement, Eremenko (5 Oct 2026) | checked |
| Arithmetic core | Lean source, compilation pending |
| Finite regression checks | previous local log supplied |
| Fuchsian compositum/finite descent | classical argument, reviewer needed |
| DCF0 base change and largest Fuchsian subfield | reviewer needed |
| Order-one dichotomy and nonorthogonality witness | reviewer needed |
| Minimal conjugate degree | reviewer needed |
| Puiseux specialization and exceptional sets | reviewer needed |
| Algebroid Nevanlinna normalization | reviewer needed |
| Full theorem in Lean | not formalized |
| Independent review, priority, attribution and AI disclosure | not completed |

A green CI run does not close the open mathematical review gates. No final release tag or external submission should be made solely on that basis.

## Reviewer checklist

* Check that the Fuchsian compositum argument handles each place of the normalization and that base extension preserves regularity.
* Check that the canonical largest subfield relation descends via dcl(B)=B, and that the finite algebraic system indeed gives a nonconstant rational function over B.
* Check the exact Hrushovski/Rosen dichotomy and the nonorthogonality witness after algebraically closing the parameter field.
* Check that the conjugates counted over kS embed into the same Puiseux field with fixed coefficient germs, and remain distinct.
* Check finite coefficient spreading out, local formal differentiation, and the bound on bad fibers; no poles of arbitrary large meromorphic functions are allowed in the exceptional set.
* Check all normalized pole counts on a common finite cover and Valiron's exact hypotheses.
* Check originality relative to Malmquist 1941, Eremenko 1982, and later literature.
