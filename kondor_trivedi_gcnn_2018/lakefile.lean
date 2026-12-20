import Lake
open Lake DSL

package «compact_group_cnn» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "863b4fa6ef1ceaa4cc239a10006b71955bb73dcd"

require TauCeti from git
  "https://github.com/TauCetiProject/TauCeti.git" @ "v4.37.0"

@[default_target]
lean_lib «CompactGroupCNN»
