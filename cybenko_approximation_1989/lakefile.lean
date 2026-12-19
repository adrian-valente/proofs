import Lake
open Lake DSL

package «cybenko_approximation» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "38b052b30f923f32ed8dc036e833f3ae0dc6a526"

@[default_target]
lean_lib «CybenkoApproximation»
