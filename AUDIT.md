# R37 publication gates — 16 December 2026

**Candidate classical argument; not a verified solution.** The following records an internal adversarial audit, not a referee report.

| Gate | State |
| --- | --- |
| Exact problem statement and scope | checked against Eremenko pp. 3–4 |
| Valiron (20) and (21) | source checked; R25 supplies a weaker sufficient classical estimate; algebroid Lean bridge still missing |
| Characteristic normalization and small-field construction | R31 Mahler/Gauss normalization, R22 compactness and differential closure; R32 ProjectVD bridge for genuine meromorphic fields passed; full algebroid growth equivalence not formalized |
| Fuchsian compositum/finite descent | R25 elementary valuation-order argument; Laurent-series rewrite repaired; latest combined build queued |
| Base descent | R28 algebraic argument replaces DCF0 descent; independent review and formalization outstanding |
| Order-one dichotomy and witness | source checked; essential for general degree >=3 in current proof; no complete Lean formalization located |
| Minimal conjugate degree | argument supplied; external review outstanding |
| Puiseux specialization and exceptional poles | expanded in R16/R23; entire formal coordinate over finite cover explained; external review outstanding |
| Ordered-cycle cancellation | R35 full polynomial coefficient space, R37 rank obstruction; partial Lean source; cover-to-local specialization outstanding |
| Local Python regression | R14 1386 cases, R15 1320 cases, R17 five constructive cases passed |
| Lean compilation and axiom checks | R19 eight named theorems verified, run 49739234114; R22: 15 named theorems verified, run 49740296090 |
| Full conjecture in Lean | R36 target definition supplied; no theorem proving target, equivalence to original statement unverified |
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

## Current R37 verification boundary

- R35 classical manuscript supersedes R31 and compiles in [run 49748038105](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49748038105). PDF compilation is not mathematical validation.
- R32 ProjectVD bridge passed in [run 49746392832](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49746392832). It verifies genuine meromorphic growth-field results and an algebraic closure type, not Valiron's full algebroid estimates or the conjecture.
- R33 repairs the Laurent-series order rewrite. R34 adds algebraic differentiation, algebraic closure stability and coefficient lifting. R35 adds ordered-cycle dimension bounds and kernels. R35 core CI found two errors in the coefficient-lifting proof; both were addressed in commit ea8f23b8fd6409098912fc4c72f0290841489e24. [Combined core run 49748650355](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49748650355) was queued at the last check. Regression passed in R35.
- R36 defines the conjecture on the actual meromorphic/algebroid field. [Bridge run 49748437377](https://github.com/Fonterwastaken/eremenko-malmquist-conjecture/actions/runs/49748437377) was queued at the last check. A definition is not a proof. The equivalence of valuation-ring regularity and the original local-ring formulation and the growth-field equivalence must be certified for a full Lean solution.
- R37 gives a conditional obstruction t <= n-e+1 before applying Hrushovski's dichotomy; it is a classical candidate supplement, not a fully formalized result.
- Remaining formalization: base descent and finite-cover geometry, Puiseux specialization, algebroid normalization and logarithmic derivative, application of the order-one dichotomy (or an alternative proof), and their assembly into the exact theorem without new axioms.
- No independent mathematical validation or claim of originality. No external submission. The original 1941 text remains unavailable for full comparison.

**Release decision:** specialist review draft only. Do not announce a verified breakthrough on the basis of PDF compilation, partial Lean checks, or an internal review.
