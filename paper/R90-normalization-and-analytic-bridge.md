# R88–R90: verified checkpoint and source normalization

16 December 2026. Research checkpoint, not a certificate of the conjecture.

## Observed completed runs

- R85 ProjectVD 49840518847: success (actual restriction under place extension, differential closure from the trivial valuation ring).
- R86 ProjectVD 49840688401: success (actual logarithmic split Gauss norm and coefficient bound).
- R87 review manuscript 49840932901: success.
- R87 VD 49840875073 and integration 49840874961: failed at the IsLocalRing instance for V.toSubring.
- R88 VD 49890781228: the instance error was eliminated; the remaining failure was the missing explicit element argument to IsUnit.of_map. Fixed in a8077074cc3097c3c6e6bbfabc04a86b4560c15b; not yet certified.
- R86 integration 49840688520: combined bridges passed, older core migration failed on four errors (renamed leadingCoeff theorem twice, zero_le arguments twice). Corrected in 3501b08e36c01751dfe17b974eac1f0492f5617c.

## New mathematical argument: normalization and domain

The original source was recovered from the link on Eremenko's unsolved-problems page, https://www.math.purdue.edu/~eremenko/uns1.html. The PDF https://www.math.purdue.edu/~eremenko/dvi/malm1.pdf is dated October 5, 2026; pp. 3–4 give Proposition 1, the definition of Fuchsian and the conjecture. The requested subfield is understood as a one-variable differential function field over the same base; the trivial coefficient field is excluded.

R90 adds a classical proof of T_proj = d T_N + O(1), for the Euclidean entire coefficient vector and the normalized root characteristic. The Gauss identity equates the sum of local root pole orders with the vanishing order of the leading entire coefficient; Jensen in the base variable yields dN. Jensen in the polynomial variable bounds the sum of positive root logs between log of the maximum coefficient minus a constant and log of that maximum plus a constant. This gives d times the proximity, completing the normalization. The apparent missing factor 1/d at the origin in the source's alternative counting formula does not change the growth field: the extra term is bounded by (d-1)N for r>1. A continuous positive monotone phi on the positive half-line extends constantly to negative radii, preserving its asymptotic condition. These arguments remove convention ambiguities classically; they are not yet a formal Lean equivalence of the source and target.

## R89–R90: analytic Lean source

New declarations in MalmquistVD:

- meromorphic_characteristic_deriv_bound: combines the actual ProjectVD proximity derivative estimate, pole counting equality and truncated counting bound to obtain T(r,f') <= 2T(r,f)+m(r,f'/f).
- meromorphic_characteristic_deriv_two_radius: combines this with the existing exceptional-set-free logarithmic derivative inequality.
- seqSmall_meromorphic_deriv: uses the genuine SeqSmall predicate. For a radius family tending to infinity with positive ordered gaps and small log radii and reciprocal-gap logarithms, small characteristic implies small derivative characteristic for nonzero meromorphic f. The positivity-log term is controlled by |T|, so no additional asymptotic hypothesis on T is hidden. These are submitted Lean scripts, not verified until their CI succeeds. The concrete choice of radius family, zero case and lift to the full differential field still require assembly.

The workflows now build the pinned upstream proximity and divisor modules. R90 manuscript PDF and new integration/VD runs were queued or running at last observation.

## Release boundary

The original Malmquist 1941 paper is indexed in Acta Mathematica 74, pp. 175–196, DOI 10.1007/BF02392253. Its archive download was inaccessible; the similarly titled 1920 paper is not the 1941 paper. Priority review remains open.

The exact final proof source unified/MalmquistProof.lean is absent. Outstanding theorem obligations include actual Fuchsian compositum closure and finite/scalar descent, minimal conjugate degree, geometric separating jets and finite specialization, algebroid proximity/counting and logarithmic derivative, good radius construction and final contradiction, source equivalence in Lean and transitive axiom audit. The complete manuscript is a candidate for specialist review, not a verified breakthrough. No independent review, priority determination or external submission has been completed.
