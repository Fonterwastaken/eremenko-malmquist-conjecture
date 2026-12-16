# R77 — constructive local expansion and verification checkpoint

16 December 2026. Internal mathematical analysis; not a referee report or a certified solution.

## Local expansion without an assumed completion isomorphism

Let R be a discrete valuation ring containing a field F, with fraction field K and uniformizer t. Suppose that the induced map F -> R/m is an isomorphism. Write i:F->R and rho:R->F for the coefficient embedding and residue map (after the isomorphism). The following is an explicit construction of the required local expansion.

For every a in R there is a unique T(a) in R such that a=i(rho(a))+t*T(a): existence is exactly the description of the kernel of rho as (t), and uniqueness follows from t != 0 and the domain property. Define c_0(a)=rho(a), c_(n+1)(a)=c_n(T(a)), and E(a)=sum_n c_n(a) X^n in F[[X]].

The identities
  T(a+b)=T(a)+T(b),
  T(i(c)*a)=i(c)*T(a),
  T(a*b)=i(rho(a))*T(b)+T(a)*b
follow by comparing the unique decompositions. The first two imply additivity and F-linearity of each coefficient by induction. For multiplicativity, E(a)=rho(a)+X E(T(a)), so the degree zero product identity is multiplicativity of rho. In degree n+1, the coefficient of E(a)E(b) is rho(a)c_(n+1)(b)+ the degree-n coefficient of E(T(a))E(b). The induction hypothesis and the third tail identity identify this with c_(n+1)(ab). Hence E is a ring homomorphism, fixes constants, and sends t to X.

If E(a)=0 then rho(a)=0 and E(T(a))=0, hence a is divisible by t^n for every n. A nonzero DVR element has finite order, so a=0. Thus E is injective. The universal property of the fraction field gives K -> F((X)). Each nonzero element of K is t^m times a unit of R, and the unit has nonzero constant coefficient; the Laurent order of its image is exactly m. This proves valuation compatibility without assuming a completion isomorphism.

For a place of a smooth one-variable function field over algebraically closed F, the residue extension is finite, hence the induced map F -> R/m is an isomorphism. Therefore the construction applies. On the embedded function field, the coefficientwise derivation plus the image of Dt times formal X-differentiation agrees with the original derivation: both are derivations with values in F((X)), agree on F(t), and the function field is finite separable over F(t). For meromorphic functions at a complex base point, apply the construction to the ring of analytic germs with parameter z-a and fraction field of meromorphic germs. The identity theorem makes restriction of global meromorphic functions injective. The recursive coefficients coincide with Taylor coefficients of analytic germs, and derivative compatibility follows from Taylor differentiation and the quotient rule.

This classical lemma supplies a direct route to the two required embeddings and their order compatibility. It does NOT prove the finite spreading-out and specialization of the differential equation, or the formal analytic germ facts in Lean. In particular a generic DVR embedding still needs to be instantiated on actual places, and the meromorphic expansion must be linked to the concrete quotient MerField. The R75 and R76 Lean source implements the residue extraction, power-series multiplication by induction, injectivity, fraction extension, and the DVR instantiation using an integral residue field. It is not yet certified by CI.

## Verified evidence at this checkpoint

- R68 uniqueness of the actual algebroid derivation: run 49786985309, success.
- R65 candidate PDF: run 49786438953, success.
- R52 main core, R55 analytic bridge, and R49 combined Puiseux/Riemann-Roch are verified at their own earlier commits. R71 inverse-jet valuation estimates and R72 generated-subring stability printed only standard axioms in the failed R72 run; its overall build failed on subring inclusion typing, already repaired in R74.
- Degree-one intrinsic place theorem and the corresponding Riemann lower bound printed only standard axioms in failed RR run 49789059580. The whole RR bridge was not green.
- R74 RR and combined-local runs 49790090533 and 49790090598 failed on a non-definitional algebraMap representation. R77 rewrites it by the actual Mathlib theorem HahnSeries.C_eq_algebraMap rather than using change. Fresh RR run 49791014863 and combined-local run 49791014813 were in progress at last check.
- R76 main-core run 49790790658: regression passed, Lean job in progress at last check. R75 core run was superseded/cancelled, not certified.
- Latest full integration run 49791014897 in progress at last check. Older integration failures included Mathlib API and style migration issues. R73 leaves dependency style warnings visible but not fatal; the kernel and axiom checks remain mandatory.

No further green result is asserted without the completed job and transitive axiom report.

## Exact release gate

The original source (Eremenko, October 5, 2026, pp. 3–4) was re-read, including page images. The target concerns differential subfields of transcendence degree one and stable local rings. At this checkpoint the file unified/MalmquistProof.lean is still absent (GitHub contents lookup returned 404). Therefore unified/check_final_proof.py necessarily returns NO-GO before invoking Lean. There is no final proof of MalmquistVD.EremenkoTarget.

The remaining theorem-level obligations are: concrete local expansions and compatible derivations (R75–R76 code submitted); finite chart specialization, cyclic orbit and trace separation; full valuation restriction/compositum, finite and scalar descent; comparison of local root counts to analytic characteristics and the two-radius growth contradiction; one unified kernel-checked proof. These are mathematical dependencies, not merely CI configuration. Independent review, historical priority and final attribution are outstanding. No external submission or breakthrough claim was made.

Release: explicitly labeled classical candidate R65 may be shared for specialist review. NO-GO for announcing an established solution or a fully formalized proof.
