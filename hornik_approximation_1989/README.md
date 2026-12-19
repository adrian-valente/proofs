# Hornik, Stinchcombe & White (1989): Multilayer Feedforward Networks are Universal Approximators

A Lean 4 + Mathlib formalization of the main results of
*Multilayer Feedforward Networks are Universal Approximators* by Kurt Hornik,
Maxwell Stinchcombe, and Halbert White (*Neural Networks* 2, 1989; pp. 359–366).

For an activation `G : ℝ → ℝ`, the formalized networks are:
- **Σ networks** (Definition 2.2): `f(x) = ∑ⱼ βⱼ · G(Aⱼ(x))` — standard single-hidden-layer feedforward networks
- **ΣΠ networks** (Definition 2.4): `f(x) = ∑ⱼ βⱼ · ∏ₖ G(Aⱼₖ(x))` — sigma-pi networks with product units

where each `A` is an affine map `x ↦ w·x + b` on `ℝ^r`.

## Formalized results

- **Theorem 2.1** (`StoneWeierstrass.lean`): For any continuous nonconstant `G`, `ΣΠ'(G)` is uniformly dense on compacta in `C'`. Proved via Stone–Weierstrass: `ΣΠ'(G)` is an algebra that separates points and vanishes nowhere.

- **Lemma 2.1** (`Metrics.lean`): Three equivalent notions of `ρ_μ`-convergence: (a) `ρ_μ(f_n, f) → 0`, (b) convergence in measure, (c) `∫ min(|f_n-f|, 1) dμ → 0`.

- **Lemma 2.2** (`Metrics.lean`): Uniform convergence on compacta implies `ρ_μ`-convergence.

- **Lemma A.1** (`Metrics.lean`): Continuous functions are `ρ_μ`-dense in measurable functions.

- **Squashing function properties** (`Squashing.lean`): Boundedness, eventual bounds near `±∞`, threshold existence, affine composition, scaling limits, ridge function properties.

- **Approximation infrastructure** (`Approximation.lean`): 1D Σ network infrastructure, affine map construction, step function approximation, composition with affine maps, cosine product identity, IVT helpers. Proof sketches for Lemmas A.2–A.5 are documented.

## Proof architecture

```text
Basic          — affine maps, Σ/ΣΠ network classes, IsSquashing, UniformDenseOnCompacta, rhoMu
Squashing      → Basic          (squashing function properties)
StoneWeierstrass → Basic        (Theorem 2.1 via mathlib Stone–Weierstrass)
Metrics        → Basic          (ρ_μ metric, Lemma 2.1, 2.2, A.1)
Approximation  → Basic          (infrastructure for Lemmas A.2–A.5)
Theorems       → Basic          (Theorems 2.2, 2.3, 2.4 — in progress)
Corollaries    → Basic          (Corollaries — in progress)
```

## Comparison with Cybenko (1989)

The sibling project `cybenko_approximation_1989/` formalizes Cybenko's proof using
Hahn–Banach and Riesz representation. Hornik et al. use a completely different
approach based on Stone–Weierstrass:

| Aspect | Cybenko | Hornik et al. |
|---|---|---|
| **Main tool** | Hahn–Banach + Riesz representation | Stone–Weierstrass theorem |
| **Style** | Functional-analytic, non-constructive | Algebraic, constructive |
| **Activation (Σ networks)** | Continuous sigmoidal | Squashing (monotone, `[0,1]`), possibly discontinuous |
| **Activation (ΣΠ networks)** | Not considered | Any continuous nonconstant `G` |
| **Domain** | Unit cube `[0,1]ⁿ` | All of `ℝʳ`, any compact subset |
| **Metrics** | Uniform norm | Uniform on compacta + `ρ_μ` + `L_p` |

## Building

The project pins Mathlib to the same revision as the Cybenko project
(`38b052b30f923f32ed8dc036e833f3ae0dc6a526`) and uses the toolchain in
`lean-toolchain` (`leanprover/lean4:v4.38.0-rc1`).

```bash
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install leanprover/lean4:v4.38.0-rc1  # once
lake update                                          # fetch pinned dependencies
lake build                                           # build all modules
```

All modules are imported by `HornikApproximation.lean`.

## Module guide

| Module | Main contents |
|---|---|
| `Basic.lean` | Affine maps, Σ/ΣΠ network definitions and classes, `IsSquashing`, `UniformDenseOnCompacta`, `rhoMu` |
| `Squashing.lean` | Squashing function properties: boundedness, thresholds, scaling limits, ridge functions |
| `StoneWeierstrass.lean` | Theorem 2.1: algebra closure, point separation, Stone–Weierstrass application |
| `Metrics.lean` | `ρ_μ` metric properties, Lemma 2.1 (convergence equivalences), Lemma 2.2, Lemma A.1 |
| `Approximation.lean` | 1D network infrastructure, step functions, composition, cosine identity, IVT helpers |
| `Theorems.lean` | Theorems 2.2, 2.3, 2.4 (in progress) |
| `Corollaries.lean` | Corollaries: L_p, multi-layer, exact representation (in progress) |
