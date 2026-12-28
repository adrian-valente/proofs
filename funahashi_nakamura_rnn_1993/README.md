# Funahashi & Nakamura (1993): Approximation of dynamical systems by continuous time recurrent neural networks

A Lean 4 + Mathlib formalization of the main results of
*Approximation of dynamical systems by continuous time recurrent neural networks*
by Kazuyuki Funahashi and Yuichi Nakamura (*Neural Networks* 6(6), 1993, 801–806;
[DOI 10.1016/S0893-6080(05)80125-X](https://doi.org/10.1016/S0893-6080(05)80125-X)).

## Main result

**Theorem 3'** (`Theorems.lean`): Any finite-time trajectory of a C¹ dynamical system
`x' = F(x)` on a compact set `K ⊆ ℝⁿ` can be uniformly approximated on `[0, T]` by the
output units of a continuous-time recurrent neural network

```
du/dt = -(1/τ)u + W·σ(u)
```

where `σ` is a sigmoid activation (squashing, C¹, bounded derivative) and `W` is a
recurrent weight matrix.

## Proof architecture

The proof follows the paper's three-step argument:

- **Step D1** (`Approximation.lean`, `ODE.lean`): Approximate `F` by a single-hidden-layer
  feedforward network `F̂(x) = A·σ(B·x + θ)` using Hornik's universal approximation theorem
  (the sibling `hornik_approximation_1989/` project). The leaky integrator
  `x̄' = -(1/τ)x̄ + F̂(x̄)` with large `τ` then approximates the original trajectory
  (Gronwall inequality).

- **Step D2** (`Embedding.lean`): Embed the leaky integrator into a pure RNN by augmenting
  the state to `z = (x, B·x + θ)`. The block weight matrix
  `W = [[0, A], [0, B·A]]` makes the pure RNN field `-(1/τ)z + W·σ(z)` match the embedded
  leaky field up to an error of `‖θ‖/τ`. A second Gronwall argument bounds the trajectory
  difference.

- **Step D3** (`Theorems.lean`): Triangle inequality combining D1 and D2.

## Module guide

| Module | Main contents |
|---|---|
| `Basic.lean` | `IsRnnSigmoid` (squashing + C¹ + bounded derivative), `rnnVectorField`, `IsRnnSolution`, `rnnOutput`, `IsRnnSigmoid.lipschitz` |
| `Approximation.lean` | `feedforwardVectorField` (`A·σ(B·x + θ)`), `leakyIntegratorField`, `exists_feedforward_approx` (Hornik) |
| `ODE.lean` | `matrixAbsSum`, `norm_mulVec_le_matrixAbsSum`, Gronwall lemmas (`dist_le_of_approx_general`), `exists_rnn_solution_on_Icc`, `exists_leaky_solution_on_Icc` (Picard-Lindelöf) |
| `Embedding.lean` | `blockWeightMatrix`, `embedState`, `embeddedVectorField`, `pureRnnVectorField`, `norm_embeddedVectorField_sub_pureRnn_le`, `lipschitzWith_embeddedVectorField` |
| `Theorems.lean` | `theorem_3_prime` (main result, D1+D2+D3), `stays_in_closedBall_bootstrap`, `theorem_4_curve_approx` (skipped) |

## LaTeX companion

The [`latex/`](latex/) directory contains a self-contained mathematical proof
with declaration-level links to the Lean source at a fixed commit. Build the PDF
with [Tectonic](https://tectonic-typesetting.github.io/):

```bash
cd latex
"$HOME/.local/bin/tectonic" funahashi-nakamura-proof.tex
```

The bounded-slope figure is checked in as TikZ. Its coordinates can be
regenerated from the exact spike formulas with
`python3 figures/render_bounded_slope.py`; this is not needed for a normal build.

## Key formalization choices

- **Vectors** are `Fin n → ℝ` with the **sup norm (L∞)**, matching the Cybenko and Hornik
  formalizations in this repository. This avoids `√n` factors that would appear with L².

- **`IsRnnSigmoid`** extends Hornik's `IsSquashing` with `ContDiff ℝ 1 σ` and
  `deriv_bounded : ∃ M, ∀ x, |deriv σ x| ≤ M`. The bounded derivative is **essential**:
  C¹ + monotone + bounded does NOT imply bounded derivative (counterexample: integral of
  a spiky function). This matches practical sigmoids (tanh, logistic).

- **Global Lipschitz bound**: The D2 constant chain uses a *global* Lipschitz bound
  `L_max = 1 + S_W·L_σ` (where `S_W = matrixAbsSum(blockWeightMatrix A (B*A))` and `L_σ`
  is from `IsRnnSigmoid.lipschitz`), NOT a local Lipschitz constant on a compact set.
  This breaks a circular dependency (local Lipschitz constant → depends on compact set →
  depends on trajectories → depends on τ).

- **S membership via bootstrap**: The leaky integrator solution does NOT stay in an
  arbitrary compact convex `S` containing `x₀` (counterexample: `S = {x₀}`). Instead,
  `Theorems.lean` uses a bootstrap argument (`stays_in_closedBall_bootstrap`) with a
  sufficiently large ball.

- **Picard-Lindelöf** requires `T < τ` (the time horizon must be less than the time
  constant). This is a mathematical fact about the leaky integrator field, not just a
  formalization artifact.

- **`matrixAbsSum`** (`∑ᵢ∑ⱼ |Wᵢⱼ|`) is used instead of the matrix operator norm, which
  is not readily available for sup-norm vectors in mathlib.

## Dependencies

- **Mathlib** pinned at `38b052b30f923f32ed8dc036e833f3ae0dc6a526`
- **Toolchain**: `leanprover/lean4:v4.38.0-rc1`
- **`hornik_approximation_1989/`** (sibling project, local path dependency) for
  `IsSquashing`, `sigmaClass`, `UniformDenseOnCompacta`, `theorem_2_4`

## Building

```bash
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install leanprover/lean4:v4.38.0-rc1  # once
lake update                                          # fetch pinned dependencies
lake build                                           # build all modules
```

All modules are imported by `FunahashiNakamuraRnn.lean`.

## Proof status

- `Basic.lean`: **Complete** (0 sorries, 171 lines)
- `Approximation.lean`: **Complete** (0 sorries, 229 lines)
- `Embedding.lean`: **Complete** (0 sorries, 477 lines)
- `ODE.lean`: Core **complete** — `exists_rnn_solution_on_Icc`, `exists_leaky_solution_on_Icc`, `dist_le_of_approx_general`, `matrixAbsSum` all proved. Optional a priori bounds and `rnn_global_existence` (unused) remain sorried (539 lines).
- `Theorems.lean`: **Theorem 3' fully proved** (506 lines). `#print axioms` shows only `[propext, Classical.choice, Quot.sound]` — no `sorryAx`. `theorem_4_curve_approx` remains `sorry` (explicitly skipped).

### Remaining sorries (non-critical)

- `rnn_global_existence` (ODE.lean): Global existence for all `t ≥ 0`. **Unused** in the main proof.
- `rnn_solution_a_priori_bound`, `leaky_a_priori_bound` (ODE.lean): Optional a priori bounds. Not needed for the main proof.
- `theorem_4_curve_approx` (Theorems.lean): Theorem 4 (curve approximation) from the paper. **Explicitly skipped** per user request.
