import Lake
open Lake DSL

package «MalmquistUnified»

require VD from git
  "https://github.com/kebekus/ProjectVD.git" @ "f79f01e5ee817e2f30145c2fd05cfc9256c11f4d"

require «lean-pool» from git
  "https://github.com/LeanPool/lean-pool.git" @ "2a841d4689dc29eaf48e9387c22d2f1cdadf2af1"

-- Root pin selected to match the verified combined LeanPool build.
-- ProjectVD's last compatible 4.36 release supplies both needed modules.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
