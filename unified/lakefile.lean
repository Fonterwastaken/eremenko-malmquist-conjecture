import Lake
open Lake DSL

package «MalmquistUnified»

require VD from git
  "https://github.com/kebekus/ProjectVD.git" @ "bf7151e8b2e7a0d878a3e3c0d9bc70c9b0e2f121"

require «lean-pool» from git
  "https://github.com/LeanPool/lean-pool.git" @ "2a841d4689dc29eaf48e9387c22d2f1cdadf2af1"

-- Root pin selected to match the verified ProjectVD bridge. The
-- LeanPool modules must be rebuilt on this version, not reused
-- as incompatible v4.36 oleans.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d9b52be35d67acc443d5524b8c8766ce6c777716"
