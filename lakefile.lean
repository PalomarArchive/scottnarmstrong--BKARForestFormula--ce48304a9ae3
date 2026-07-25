import Lake
open Lake DSL

package «bkar_forest_formula» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.26.0"

@[default_target]
lean_lib «BKAR» where
  roots := #[`BKAR]
  globs := #[`BKAR, `BKAR.+]

lean_lib «Audit» where
  globs := #[`Audit.+]
