# R32 publication gates — 16 December 2026

**Candidate classical argument; not a verified solution.** The following records an internal adversarial audit, not a referee report.

| Gate | State |
| --- | --- |
| Exact problem statement and scope | checked against Eremenko pp. 3–4 |
| Valiron (20) and (21) | source checked; R25 supplies a weaker sufficient classical estimate; algebroid Lean bridge still missing |
| Characteristic normalization and small-field construction | R31 Mahler/Gauss normalization, R22 compactness and differential closure; R32 ProjectVD bridge for genuine meromorphic fields (fresh CI required) |
| Fuchsian compositum/finite descent | R25 elementary valuation-order argument; Laurent-series Lean additions awaiting new CI |
| Base descent | R28 algebraic argument replaces DCF0 descent; independent review and formalization outstanding |
| Order-one dichotomy and witness | source checked; essential for general degree >=3 in current proof; no complete Lean formalization located |
| Minimal conjugate degree | argument supplied; external review outstanding |
| Puiseux specialization and exceptional poles | expanded in R16/R23; entire formal coordinate over finite cover explained; external review outstanding |
| Symmetric cancellation | R29 one-pole integral basis and dimension argument; partial Lean source; cover-to-local specialization outstanding |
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

## Current R32 verification boundary

- R31 classical manuscript integrates R25, R28 and R29; its own PDF workflow is separate from the verified R22 PDF.
- R31 degree <=2 removes the model-theoretic independence step, not the remaining analytic/geometry formalization requirements.
- ProjectVD run 49745015586 built the upstream modules successfully and printed seven standard-only axiom reports, but returned failure because the bridge abbreviation required a noncomputability annotation. R32 adds that annotation. Do not mark the bridge verified before fresh CI succeeds.
- New Laurent-series proofs must pass their own CI. R22 is the last verified baseline at the time of this note.
- No independent mathematical validation or claim of originality. No external submission.
