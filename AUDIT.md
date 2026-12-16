# R23 publication gates — 16 December 2026

**Candidate classical argument; not a verified solution.** The following records an internal adversarial audit, not a referee report.

| Gate | State |
| --- | --- |
| Exact problem statement and scope | checked against Eremenko pp. 3–4 |
| Valiron (20) and (21) | checked against original pp. 29–30 |
| Characteristic normalization and small-field construction | expanded in R16, compactness proof and alternate differential closure added in R22 |
| Fuchsian compositum/finite descent | argument supplied; external review outstanding |
| DCF0 base descent | argument supplied; external review outstanding |
| Order-one dichotomy and witness | source checked; application supplied; external review outstanding |
| Minimal conjugate degree | argument supplied; external review outstanding |
| Puiseux specialization and exceptional poles | expanded in R16/R23; entire formal coordinate over finite cover explained; external review outstanding |
| Symmetric cancellation | dimension proof, exact constructive cases and partial Lean source |
| Local Python regression | R14 1386 cases, R15 1320 cases, R17 five constructive cases passed |
| Lean compilation and axiom checks | R19 eight named theorems verified, run 49739234114; R22: 15 named theorems verified, run 49740296090 |
| Full conjecture in Lean | not formalized |
| Independent specialist review | not completed |
| Priority / original 1941 full-text comparison | not completed |
| Final authorship and AI disclosure | not approved |
| Journal or preprint submission | not performed |

## Critical reviewer checklist

1. Confirm descent of the unique largest Fuchsian field over an arbitrary algebraically closed differential parameter field and separable recovery from the fiber relation.
2. Confirm the use of model-theoretic nonorthogonality with an algebraically closed common parameter field and the pairwise-to-joint independence consequence.
3. Check minimality of the conjugate degree and the fixed field construction inside the relative algebraic closure of S(x).
4. Check that the local Laurent-field embeddings preserve the distinct conjugate tuples and the full polar Puiseux cycle, including when non-small meromorphic coefficients have poles.
5. Check finite coefficient spreading out, valuation normalization and the exceptional-pole estimate with multiplicities.
6. Compare the method with the original 1941 paper and subsequent research.

Do not infer the conjecture from the Lean arithmetic/linear-algebra checks. A successful CI run is a necessary reproducibility step for those fragments, not sufficient for a mathematical publication claim.

R22 consolidated LaTeX PDF built successfully in run 49740345603. See `paper/R23-proof-audit.md` for the latest internal audit. Full original 1941 text still unavailable after DOI, archive, Springer and Project Euclid attempts.
