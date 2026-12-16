# R97–R103: geometric integration and finite local derivative argument

16 December 2026. Research checkpoint, not a certificate of the full conjecture.

## Verified results

- R96 ProjectVD run 49897235309: success. The actual sequential meromorphic field, its relative algebraic closure, and the scaled-radius differential stability theorem passed the standard axiom audit.
- R96 unified run 49897235519 failed on instance search for FaithfulSMul; R97 a92d2688 increased the scoped heartbeat limit without changing any statement.
- R97 unified run 49905223258: success. Combined bridges, migrated old core and axiom audit passed together. Exact theorem gate explicitly reported NO-GO because MalmquistProof.lean is missing.
- R100 review manuscript PDF run 49906888027: success. This is typesetting evidence only.
- R98 geometry build 49905961604 compiled all preceding dependencies, then failed on the explicit power-series/Laurent coercion in exists_placeLaurentEmbedding. Corrected in R102 9fee3857. R98 commits before 354236d9 did not compile the new geometry file, so their green runs do not certify its contents.

## New contributions, pending verification

R98 constructs the DVR of an actual intrinsic FunctionField.Place by passing to its coordinate chart. It uses the verified residue degree-one theorem and the constructed split-DVR Laurent embedding from the old core, and selects a single expansion for every place to apply the actual RR kernel to coherent jets. It does not yet identify all valuations of a general transcendence-degree-one field with intrinsic discrete places or construct the polar-normalized parameter W required by the cancellation.

R99–R101 replace the infinite-series Leibniz bottleneck by a finite local argument. The new manuscript R100 gives a complete classical proof of the local bound: a curve local ring V is a localization of B[a_1,...,a_s]. The finite set of derivatives of the generators bounds the pole orders of derivatives throughout V by the Leibniz and quotient rules. With t a uniformizer, choose the least such nonnegative bound M and write p=max(0,-ord(Dt)). Every y in V can be written c+tz, with c in B and z in V. Thus ord(Dy) >= -max(p,M-1). Minimality implies M<=p. If p=0, V is stable; otherwise for f=t^m u, m nonzero and u a unit, the first term of Df=m t^(m-1)u Dt+t^m Du has strictly smaller order and gives ord(Df)=m-p-1. The proof works for negative m as well, by the quotient rule. It avoids proving a full infinite-series derivation. Related normalization arguments are acknowledged in Posner 1960 and Seidenberg 1966.

The Lean geometry module now contains derivative_bound_subring_closure, derivative_bound_div_unit, derivative_bound_sharpen, polar_order_from_unit_bound, derivative_bound_of_finite_local_model. The contraction theorem still requires its finite-power bound and residue decomposition to be derived from actual curve places. The positive-order formula must be translated into normalized integer orders; the actual local finite model must be supplied. The remaining finite-jet derivative calculation can use the same uniform bound and finite remainder estimates.

R103 constructs the stable local image of a Fuchsian subfield inside an arbitrary place of the compositum, then forms the generated stable subring with fraction field the actual compositum. The local polar obstruction must still be applied to this ring to prove unconditional Fuchsian compositum closure. No final proof is asserted from this source.

## Exact remaining dependency chain

1. Compile R103 geometry and audit every transitive axiom. Fix actual CI errors before further assembly. Current run 49907470491. R102 coercion fix run 49907122252.
2. Actual finite presentation of curve local rings, residue splitting, discrete valuation classification, contraction and normalized polar formula; prove regularity of compositum via the constructed stable fraction ring. No assumption of the target local criterion in the final theorem.
3. Largest Fuchsian subfield and finite Galois descent; scalar base descent using actual tensor-product degree and intersection statements.
4. Good radii from the original growth counterexample; include coefficient field and z, exclude x, and select minimal conjugate degree. The R96 small field stability is now available in the unified environment.
5. Actual geometry of pairwise-independent tuples; simultaneous RR jets in the polar-normalized coordinate W; nonconstant trace and global finite specialization.
6. Local-root characteristic and proximity/counting with multiplicities; algebroid logarithmic derivative, good-germ full-cycle cancellation, exceptional pole and growth contradiction.
7. Exact final theorem source unified/MalmquistProof.lean, independent release witness, source equivalence in Lean and transitive axiom audit.
8. Independent expert review and historical priority; archive reproducible release. No external publication has been submitted.

Source rechecked 16 December via Eremenko's unsolved-problems page and the linked October 5, 2026 PDF (pages 3–4). The Malmquist generalization is not marked solved on that page. This is not a priority certificate.
- https://www.math.purdue.edu/~eremenko/uns1.html
- https://www.math.purdue.edu/~eremenko/dvi/malm1.pdf
- Posner, Integral closure of differential rings, Pacific J. Math. 10 (1960), 1393–1396, https://msp.org/pjm/1960/10-4/pjm-v10-n4-p32-p.pdf

Release state: NO-GO for a certified breakthrough. The classical manuscript is a candidate for specialist review. Exact final theorem is still absent. The new geometry source and pending CI must not be described as fully verified.

## Additional completed R99 run

Run 49906397624 failed on the same earlier power-series coercion. Its actual axiom reports for intrinsic_place_dvr, derivative_bound_subring_closure and derivative_bound_div_unit contain only propext, Classical.choice and Quot.sound, so those individual declarations elaborated without sorryAx. The dependent Laurent embedding and RR jet declarations had sorryAx in that failed run and are not certified. The corrected R102/R103 full module runs must still pass.
