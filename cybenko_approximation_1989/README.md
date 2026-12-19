# Cybenko (1989): approximation by superpositions of a sigmoidal function

A Lean 4 + Mathlib formalization of the main results of
*Approximation by Superpositions of a Sigmoidal Function* by George Cybenko
(*Mathematics of Control, Signals, and Systems* 2, 1989;
[DOI 10.1007/BF02551274](https://doi.org/10.1007/BF02551274)).

For an activation `σ : ℝ → ℝ`, the formalized networks are the finite sums
`G(x) = ∑ j, v j * σ (∑ i, y j i * x i + θ j)` on the unit cube
`I_n = [0,1]^n`. The project proves:

- **Lemma 1:** every bounded measurable sigmoidal activation is discriminatory;
- **Theorem 1:** continuous discriminatory activations give uniformly dense
  finite network sums in `C(I_n, ℝ)`;
- **Theorem 2:** the same density holds for every continuous sigmoidal activation;
- **Theorem 3:** for every bounded measurable target `f` and `ε > 0`, some finite
  network approximates `f` within `ε` on a measurable set of volume at least
  `1 - ε`. This is stronger than the paper's finite-partition decision-function
  statement.

The later `L¹` results (Theorems 4 and 5) are outside the current scope.

## Proof architecture

The imports between project modules are (with Mathlib imports omitted):

```text
Density             → Basic
Measure             → Basic
Representation      → Density, Measure, RieszKantorovich
DiscriminatoryLimit → Measure, Sigmoidal
DiscriminatoryFourier → Measure
Discriminatory      → DiscriminatoryFourier, DiscriminatoryLimit, Measure, Sigmoidal
Decision            → Basic
Theorems            → Decision, Discriminatory, Representation
```

`Basic`, `Sigmoidal`, and `RieszKantorovich` have no project-module dependencies.

Notable formalization choices:

- `networkSubmoduleOnCube` is a submodule of `C(unitCube n, ℝ)`, while
  `mem_networkSubmoduleOnCube_iff` recovers explicit finite network sums.
- The general density criterion uses a quotient by the submodule's topological
  closure and Hahn–Banach.
- Mathlib has positive Riesz–Markov–Kakutani representation but not the signed
  dual version needed here. `RieszKantorovich.lean` therefore proves the
  positive decomposition of an arbitrary continuous functional; `Measure.lean`
  and `Representation.lean` turn that into signed-measure representation.
- Lemma 1 uses scaled-sigmoid dominated convergence, pushforward measures,
  `Measure.ext_of_Ici`, and `Measure.ext_of_charFun`. This avoids the paper's
  incorrect interval-simple-function density assertion in `L∞`.
- Theorem 3 uses `L¹` density of continuous functions and Markov's inequality
  instead of Lusin's theorem. Its target class is arbitrary bounded measurable
  functions, with continuous sigmoidal activations.

## Module guide

| Module | Main contents |
|---|---|
| `Basic.lean` | Unit cube, ridge maps, plain and on-cube network spans, explicit finite sums |
| `Sigmoidal.lean` | `IsSigmoidal`, nonconstancy, continuous boundedness, scaling limits |
| `Density.lean` | `dense_of_forall_dual_eq_zero` and network density from dual annihilators |
| `RieszKantorovich.lean` | `exists_positive_decomposition` for continuous functionals on compact T2 spaces |
| `Measure.lean` | `IsDiscriminatoryOnCube`, signed integrals, positive and signed Riesz infrastructure |
| `Representation.lean` | `signedRieszRepresentation_unitCube` and Theorem 1 |
| `DiscriminatoryLimit.lean` | Halfspace/hyperplane vanishing by dominated convergence |
| `DiscriminatoryFourier.lean` | Measure vanishing from pushforwards and Fourier uniqueness |
| `Discriminatory.lean` | Lemma 1 for bounded measurable and continuous sigmoidal activations |
| `Decision.lean` | Large-set approximation from any uniform-density hypothesis |
| `Theorems.lean` | Final Theorem 2 and Theorem 3 specializations |

The principal final declarations are:

- `isDiscriminatoryOnCube_of_bounded_measurable_sigmoidal`;
- `dense_networkSubmoduleOnCube_of_discriminatory`;
- `dense_networkSubmoduleOnCube_of_continuous_sigmoidal`;
- `exists_finiteNetworkOnCube_approx_of_continuous_sigmoidal`;
- `exists_finiteNetworkOnCube_approx_on_large_set_of_continuous_sigmoidal`.

## Pedagogical proof with Lean links

The [LaTeX companion](latex/cybenko-proof.pdf) presents Lemma 1 and Theorems 1–3
as a self-contained mathematical proof. Its identifiers link to the exact Lean
source at the pinned commit `3859c4ed4dadcd680f365da1bf7d828c2d4d4d6b`;
external Mathlib ingredients are marked separately and link to their project
usage sites. The final section distinguishes the formalized results from the
paper's unformalized Theorems 4–5 and explains the two repairs to the original
proofs.

The sources are in [`latex/`](latex/), with the master document at
[`latex/cybenko-proof.tex`](latex/cybenko-proof.tex). Rebuild the PDF with
[Tectonic](https://tectonic-typesetting.github.io/):

```bash
cd latex
tectonic cybenko-proof.tex
```

## Building

The project pins Mathlib to the exact revision in `lake-manifest.json`
(`38b052b30f923f32ed8dc036e833f3ae0dc6a526`) and uses the toolchain in
`lean-toolchain` (`leanprover/lean4:v4.38.0-rc1`).

```bash
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install leanprover/lean4:v4.38.0-rc1  # once
lake update                                          # fetch pinned dependencies
lake build                                           # build all modules
```

All modules are imported by `CybenkoApproximation.lean`; no `sorry`, `axiom`, or
`unsafe` declarations are used.
