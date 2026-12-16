# R91–R96 — verification and release checkpoint

16 December 2026. Internal checkpoint, not a referee report.

## Confirmed Lean results

R90 PDF 49891442959 passed. R90 VD 49891499845 failed on a single pointwise nonnegativity elaboration, which R91 corrected. R91 VD run 49896448800 completed successfully. Its actual transitive axiom reports for valuationSubring_exists_extension, valuationFuchsian_restrict, meromorphic_characteristic_deriv_bound, meromorphic_characteristic_deriv_two_radius and seqSmall_meromorphic_deriv contain only propext, Classical.choice and Quot.sound. These are formal results about the named statements, not a certificate of the entire conjecture.

R92 changes the release audit: independent audit module imports canonical CombinedBridges and separately compiled MalmquistProof; the proof cannot simply replace the intended target with a different declaration. The integration workflow builds importable .olean modules, reports NO-GO if the final proof source is absent, and requires the exact witness on manual release-check dispatch. This new gate remains to be tested end-to-end with a genuine final witness. The new CI runs are still pending.

## Mathematical and formal work submitted

R93 c9ab5a45: transfer SeqSmall differentiation to the actual meromorphic function field, including the zero case and finite order of a nonzero quotient-field element. R94 ca9672eb: restrict the derivation to the actual sequential meromorphic intermediate field, use separable implicit differentiation of minimal polynomials, and transfer stability to the relative algebraic closure. R96 585e4701: use the actual scaled family r_j+c/H_j to discharge ordering, divergence, log-radius and reciprocal-gap error hypotheses. The initial selection of r_j and H_j from the original growth counterexample must still be formally assembled. These submissions are unverified until their own CI completes; none is declared closed just because the source exists.

R95 58cff32a: the manuscript now reduces an arbitrary transcendence-degree-one differential extension A/B to C=B(x,Dx) for a transcendental x. D maps B(x) into C by the quotient rule; differentiation of the separable minimal equation of Dx over B(x) shows D(Dx) is in C. Hence C is a finitely generated differential subfield, and a Fuchsian subfield found in C also lies in A. This removes a potential scope ambiguity in the source conjecture without changing the existing formal target. The transfer is a classical argument, not yet a Lean theorem.

Original source checked on 16 December via Eremenko's list and the actual PDF (pp. 3–4):
- https://www.math.purdue.edu/~eremenko/uns1.html
- https://www.math.purdue.edu/~eremenko/dvi/malm1.pdf
The list still gives the generalization without a solved annotation. This is not a priority certificate. Malmquist's 1941 archive record (Acta Math. 74, 175–196, DOI 10.1007/BF02392253) was identified at https://archive.ymsc.tsinghua.edu.cn/pacm_paperurl/20170108203117834945632; its actual PDF download was inaccessible.

## Critical remaining obligations, with completion tests

P0: integration. Confirm R91 and later unified runs, compile all modules at one pinned dependency graph, and verify transitive axioms of each new declaration. Acceptance: successful unified build and exact reports; preserve old verified core.

P1: geometric Fuchsian closure. Prove the valuation/DVR and regular local-ring equivalence for actual one-variable function fields; identify the coefficient-compatible Laurent embedding and its derivative; apply the already proved polar obstruction to the actual generated stable subring with fraction field the compositum. Acceptance: no assumed Fuchsian compositum closure or polar-order formula in the final theorem.

P2: finite and scalar descent. Prove maximal Fuchsian subfield existence from compositum closure, finite Galois descent and scalar descent (degree preservation and intersection under independent tensor copies). Acceptance: actual fields and embeddings, no axiom encoding the needed descent conclusion.

P3: growth reduction. Choose good radii from the characteristic, prove inclusion of the initial coefficient field and z, exclusion of x, stability of the resulting small algebroid field, and reduction to minimal conjugate degree. Acceptance: all hypotheses of R96 derived from the conjecture, not supplied by an oracle.

P4: geometry and trace. Prove the minimal-degree pairwise independence, find the actual smooth point and pairwise cotangent directions, and build the Riemann–Roch cancellation kernel with genuine jet maps. Acceptance: trace not in S for the constructed f, not just a finite Vandermonde lemma.

P5: analytic local realization. Construct normalized local-root counting and proximity with multiplicities; prove characteristic equivalence and the algebroid two-radius logarithmic derivative. Formalize finite model specialization, differential compatibility of Puiseux embeddings, full cycles and cancellation at every good germ. Acceptance: no analytic counting or geometric model theorem assumed without proof or verified import.

P6: growth contradiction and exact theorem. Establish proximity and integrated exceptional pole bounds for u, deduce u in S and contradiction. Construct unified/MalmquistProof.lean proving EremenkoProof.final : MalmquistVD.EremenkoTarget, check source equivalence and the full transitive axiom report. Acceptance: independent exact witness audit succeeds.

P7: scientific review and publication. Check against Malmquist 1941, Eremenko 1982, Kecker 2014, Valiron 1931, Mokhonko and related literature. Obtain independent expert review of the entire mathematical argument; document attribution, AI assistance, and final author responsibility. Archive exact commit, paper PDF, toolchain manifest, build logs, and reviewer responses before submitting a claimed solution.

## Release state

Candidate manuscript for review: available. Full formalization: open. Independent review and priority: open. Exact proof file: absent at R96. No breakthrough announcement, journal submission or independent endorsement has been made.

Current run references: R91 VD 49896448800 (success), R91 unified 49896448732 (last observed in progress), R96 VD 49897235309, R96 unified 49897235519 and R95 manuscript 49897116911 (last observed queued). Inspect current status rather than interpreting these historical observations as current results.
