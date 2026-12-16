import Lake
open Lake DSL

package «MalmquistUnified»

require VD from git
  "https://github.com/kebekus/ProjectVD.git" @ "f79f01e5ee817e2f30145c2fd05cfc9256c11f4d"

require «lean-pool» from git
  "https://github.com/LeanPool/lean-pool.git" @ "2a841d4689dc29eaf48e9387c22d2f1cdadf2af1"

-- Root pin selected to match the actual Mathlib manifest of ProjectVD 4.36.
-- The earlier LeanPool Mathlib pin lacked two ProjectVD lemmas.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "82c5177d47b4a5caa92b86edfeb714d9bd940e80"
