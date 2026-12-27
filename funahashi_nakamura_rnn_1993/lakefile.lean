import Lake
open Lake DSL

package «funahashi_nakamura_rnn» where
  leanOptions := #[
    ⟨`weak.linter, true⟩
  ]

require «hornik_approximation» from "../hornik_approximation_1989"

@[default_target]
lean_lib «FunahashiNakamuraRnn» where
  roots := #[`FunahashiNakamuraRnn]
