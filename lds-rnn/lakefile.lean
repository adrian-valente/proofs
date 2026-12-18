import Lake
open Lake DSL

package «lds_rnn» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "master"

@[default_target]
lean_lib «LdsRnn» where

lean_exe scratch where
  root := `Scratch.T
