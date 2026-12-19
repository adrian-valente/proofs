# Cybenko (1989): approximation by superpositions of a sigmoidal function

A Lean 4 + Mathlib formalization of selected parts of
*Approximation by Superpositions of a Sigmoidal Function* by George Cybenko
(*Mathematics of Control, Signals, and Systems* 2, 1989;
[DOI 10.1007/BF02551274](https://doi.org/10.1007/BF02551274)).

The paper proves that finite sums of the form
`G(x) = ∑_{j=1}^N v_j σ(y_jᵀ x + θ_j)` are dense in `C(I_n)` (continuous
functions on the unit cube `I_n = [0,1]^n` with the uniform norm) whenever the
activation `σ` is continuous and sigmoidal. The proof shows sigmoidal ⇒
discriminatory (Lemma 1 / Theorem 2, via Hahn–Banach and the Riesz
representation theorem) and discriminatory ⇒ dense (Theorem 1).

## Project layout and proof status

| File | Paper location | Contents | Status |
|---|---|---|---|
| `CybenkoApproximation/Basic.lean` | §2, definitions of `I_n` and `G(x)` | Unit cube, ridge maps, network submodules (plain and on-cube), explicit finite network sums, continuity/compactness lemmas | **Built and proved** (`lake build` succeeds) |
| `CybenkoApproximation/Sigmoidal.lean` | §2, Definitions 1–2 | Sigmoidal and discriminatory activations | Owned by another agent, not yet present |
| `CybenkoApproximation/Measure.lean` | §3, Hahn–Banach / Riesz argument | Signed measures annihilating the network space | Owned by another agent, not yet present |
| `CybenkoApproximation/Density.lean` | §2, Theorems 1–2 | Density of finite network sums in `C(I_n)` | Owned by another agent, not yet present |
| `CybenkoApproximation/Decision.lean` | §4, remarks | Decision-theoretic corollaries | Owned by another agent, not yet present |

Only `Basic.lean` exists so far; the remaining modules are left to their owning
agents.

## Definitions in `Basic.lean`

Vectors in `ℝⁿ` are functions `Fin n → ℝ`; the paper's `yᵀ x` is
`∑ i, y i * x i`. Two parallel developments are provided:

**Plain functions on `ℝⁿ`:**

- `unitCube n : Set (Fin n → ℝ)` — the unit cube `K = [0,1]ⁿ` (the paper's
  `I_n`), with `mem_unitCube_iff`, `unitCube_nonempty`, `isCompact_unitCube`.
- `ridge σ y θ : (Fin n → ℝ) → ℝ` — the ridge map `x ↦ σ (∑ i, y i * x i + θ)`.
- `networkSubmodule σ n : Submodule ℝ ((Fin n → ℝ) → ℝ)` — the span of all ridge
  maps.
- `finiteNetwork σ v y θ` — the explicit finite network sum
  `x ↦ ∑ j, v j * ridge σ (y j) (θ j) x` over a finite index type.
- `ridge_mem_networkSubmodule`, `finiteNetwork_mem_networkSubmodule`, and
  `mem_networkSubmodule_iff` — the span consists exactly of the explicit finite
  network sums.
- `continuous_ridge`, `continuous_finiteNetwork` — continuity when `σ` is
  continuous.

**Continuous maps on the cube `C(unitCube n, ℝ)`** (the setting of Theorem 1):

- `ridgeOnCube hσ y θ : C(unitCube n, ℝ)` — a continuous ridge map restricted to
  `K`, with `ridgeOnCube_apply`.
- `networkSubmoduleOnCube σ n hσ : Submodule ℝ C(unitCube n, ℝ)` — the span of
  all continuous ridge maps on the cube; this is the submodule whose density in
  the uniform norm is Cybenko's Theorem 1.
- `finiteNetworkOnCube σ hσ v y θ : C(unitCube n, ℝ)` — the explicit finite
  network sum restricted to `K`, with `finiteNetworkOnCube_apply`,
  `finiteNetworkOnCube_apply_eq_sum` (the formula
  `G(x) = ∑ j, v j * σ (∑ i, y j i * x i + θ j)`),
  `continuous_finiteNetworkOnCube`, and `finiteNetworkOnCube_eq_sum`
  (`= ∑ j, v j • ridgeOnCube hσ (y j) (θ j)`).
- `ridgeOnCube_mem_networkSubmoduleOnCube`,
  `finiteNetworkOnCube_mem_networkSubmoduleOnCube`, and
  `mem_networkSubmoduleOnCube_iff` — membership lemmas and the characterization
  of the on-cube span as exactly the explicit finite network sums on the cube.

## Building

The project pins Mathlib to the exact revision recorded in
`lake-manifest.json` (`38b052b30f923f32ed8dc036e833f3ae0dc6a526`, Mathlib
`master`) and uses the toolchain that revision requires
(`leanprover/lean4:v4.38.0-rc1`, see `lean-toolchain`).

```bash
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install leanprover/lean4:v4.38.0-rc1   # once, via elan
lake update                                            # fetch pinned Mathlib (+ build cache)
lake build                                             # build this project
```

`lake build` currently succeeds with no errors and no warnings.
