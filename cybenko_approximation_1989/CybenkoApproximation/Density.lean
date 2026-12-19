module

public import CybenkoApproximation.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Cybenko (1989), "Approximation by superpositions of a sigmoidal function": density via Hahn–Banach

This file proves the functional-analytic heart of Cybenko's Theorem 1: a submodule of a
real normed space is dense whenever the only continuous linear functional annihilating it
is zero.  The proof is the standard quotient argument — if the submodule is not dense, its
topological closure is a proper closed subspace, the quotient by that closure is a
nontrivial normed space, and Hahn–Banach (`SeparatingDual.exists_ne_zero`) produces a
nonzero continuous functional on the quotient; composing with the quotient map gives a
nonzero functional on the original space annihilating the submodule, contradiction.

We then specialize to the network submodule `networkSubmoduleOnCube σ n hσ` of
`C(unitCube n, ℝ)`: if every continuous linear functional vanishing on all ridge maps
`ridgeOnCube hσ y θ` is zero, then the network submodule is dense in the uniform norm.
Finally we derive the explicit `ε`-approximation by a finite network sum
`finiteNetworkOnCube` from the metric characterization of density.
-/

@[expose] public section

set_option linter.style.haveILetI false

namespace CybenkoApproximation

open Set
open Submodule

variable {n : ℕ}

/-- The unit cube `K = [0,1]ⁿ` is compact, so `C(K, ℝ)` carries the uniform norm.
We register this as a local instance so that the normed space structure on
`C(unitCube n, ℝ)` is available throughout this file. -/
local instance compactSpace_unitCube (n : ℕ) : CompactSpace (unitCube n) :=
  (isCompact_iff_compactSpace.mp (isCompact_unitCube n))

/-! ### General Hahn–Banach density criterion -/

/-- **General Hahn–Banach density criterion.** Let `E` be a real normed space and `S` a
submodule. If every continuous linear functional `L` on `E` that annihilates all of `S` is
zero, then `S` is dense in `E`.

The proof uses the quotient by `S.topologicalClosure`: if `S` is not dense then
`S.topologicalClosure ≠ ⊤`, so the quotient `E ⧸ S.topologicalClosure` is a nontrivial
normed space (the closure is closed, so the quotient norm is a norm, not just a seminorm).
By `SeparatingDual.exists_ne_zero` (Hahn–Banach) there is a nonzero continuous functional
`f` on the quotient; composing with the continuous quotient map `S.topologicalClosure.mkQL`
yields a nonzero `L : StrongDual ℝ E` annihilating `S.topologicalClosure`, hence `S`,
contradicting the hypothesis. -/
theorem dense_of_forall_dual_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E)
    (h : ∀ (L : StrongDual ℝ E), (∀ x ∈ S, L x = 0) → L = 0) :
    Dense (S : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  by_contra hne
  -- `S.topologicalClosure` is a proper closed subspace of `E`.
  have h_closed : IsClosed (S.topologicalClosure : Set E) :=
    Submodule.isClosed_topologicalClosure S
  haveI : IsClosed (S.topologicalClosure : Set E) := h_closed
  -- Since the closure is proper, the quotient is nontrivial.
  haveI : Nontrivial (E ⧸ S.topologicalClosure) :=
    Submodule.Quotient.nontrivial_iff.mpr hne
  -- Pick a nonzero element of the quotient.
  obtain ⟨x, hx⟩ := exists_ne (0 : E ⧸ S.topologicalClosure)
  -- Hahn–Banach: a nonzero continuous functional on the quotient separating `x` from `0`.
  obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hx
  -- Pull `f` back to `E` along the quotient map.
  let L : StrongDual ℝ E := f.comp S.topologicalClosure.mkQL
  have hL_ann : ∀ x ∈ S, L x = 0 := by
    intro y hy
    have hy_cl : y ∈ S.topologicalClosure := Submodule.le_topologicalClosure S hy
    have h_mkQ : S.topologicalClosure.mkQL y = 0 := by
      rw [Submodule.mkQL_apply]
      exact ((Submodule.Quotient.mk_eq_zero (p := S.topologicalClosure) (x := y)).mpr hy_cl)
    simp [L, h_mkQ]
  have hL_ne_zero : L ≠ 0 := by
    intro hLzero
    apply hf
    -- Lift `x` to a representative `z : E`; then `L z = f x`.
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective S.topologicalClosure x
    have hLz : L z = f x := by
      simp [L, hz, Submodule.mkQL_apply]
    have hLz_zero : L z = 0 := by rw [hLzero]; rfl
    rw [hLz] at hLz_zero
    exact hLz_zero
  exact hL_ne_zero (h L hL_ann)

/-! ### Specialization to the network submodule on the cube -/

/-- If a continuous linear functional on `C(K, ℝ)` annihilates every continuous ridge map
`ridgeOnCube hσ y θ`, then it annihilates the whole network submodule
`networkSubmoduleOnCube σ n hσ`.  This extends generator annihilation to the span by
`Submodule.span_induction`. -/
theorem annihilates_networkSubmoduleOnCube_of_annihilates_ridgeOnCube
    {σ : ℝ → ℝ} (hσ : Continuous σ) (L : StrongDual ℝ C(unitCube n, ℝ))
    (hL : ∀ (y : Fin n → ℝ) (θ : ℝ), L (ridgeOnCube hσ y θ) = 0) :
    ∀ x ∈ networkSubmoduleOnCube σ n hσ, L x = 0 := by
  intro x hx
  unfold networkSubmoduleOnCube at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨y, θ, rfl⟩
    exact hL y θ
  | zero => simp
  | add x y _ _ ihx ihy => simp [ihx, ihy]
  | smul a x _ ih => simp [ih]

/-- **Density of the network submodule from a discriminatory-type hypothesis.**
If every continuous linear functional `L` on `C(unitCube n, ℝ)` that vanishes on all
continuous ridge maps `ridgeOnCube hσ y θ` is zero, then the network submodule
`networkSubmoduleOnCube σ n hσ` is dense in `C(unitCube n, ℝ)` with the uniform norm.

This is the functional-analytic reduction of Cybenko's Theorem 1: the full theorem
follows by showing that a sigmoidal `σ` is *discriminatory*, i.e. any signed Borel
measure `μ` on `K` with `∫ σ(yᵀx + θ) dμ(x) = 0` for all `y, θ` must be zero; by the
Riesz representation theorem such a `μ` gives a continuous linear functional on `C(K, ℝ)`
annihilating all ridge maps, hence zero by the hypothesis here, so `μ = 0`. -/
theorem dense_networkSubmoduleOnCube_of_forall_dual_eq_zero
    {σ : ℝ → ℝ} (hσ : Continuous σ)
    (h : ∀ (L : StrongDual ℝ C(unitCube n, ℝ)),
      (∀ (y : Fin n → ℝ) (θ : ℝ), L (ridgeOnCube hσ y θ) = 0) → L = 0) :
    Dense (networkSubmoduleOnCube σ n hσ : Set C(unitCube n, ℝ)) := by
  refine dense_of_forall_dual_eq_zero (networkSubmoduleOnCube σ n hσ) ?_
  intro L hL_span
  -- `hL_span` says `L` annihilates the whole span; in particular it annihilates
  -- each generator `ridgeOnCube hσ y θ`, so `h` applies.
  apply h L
  intro y θ
  exact hL_span (ridgeOnCube hσ y θ) (ridgeOnCube_mem_networkSubmoduleOnCube σ hσ y θ)

/-- The two hypotheses — "every functional annihilating the ridge maps is zero" and
"every functional annihilating the whole network submodule is zero" — are equivalent.
This lemma records the forward direction (generator annihilation extends to the span);
the reverse direction is immediate since each ridge map lies in the submodule. -/
theorem forall_dual_eq_zero_networkSubmoduleOnCube_iff
    {σ : ℝ → ℝ} (hσ : Continuous σ) :
    (∀ (L : StrongDual ℝ C(unitCube n, ℝ)),
      (∀ (y : Fin n → ℝ) (θ : ℝ), L (ridgeOnCube hσ y θ) = 0) → L = 0) ↔
    (∀ (L : StrongDual ℝ C(unitCube n, ℝ)),
      (∀ x ∈ networkSubmoduleOnCube σ n hσ, L x = 0) → L = 0) := by
  constructor
  · intro h L hL_span
    apply h L
    intro y θ
    exact hL_span (ridgeOnCube hσ y θ) (ridgeOnCube_mem_networkSubmoduleOnCube σ hσ y θ)
  · intro h L hL_ridge
    apply h L
    exact annihilates_networkSubmoduleOnCube_of_annihilates_ridgeOnCube hσ L hL_ridge

/-! ### Explicit `ε`-approximation by a finite network sum -/

/-- **Explicit `ε`-approximation.** If the network submodule is dense in `C(K, ℝ)`, then
for every continuous function `f` on the cube and every `ε > 0` there exists a finite
network sum `finiteNetworkOnCube σ hσ v y θ` within uniform distance `ε` of `f`.

This is the concrete approximation statement of Cybenko's Theorem 1: any `f ∈ C(I_n)`
can be uniformly approximated by superpositions `G(x) = ∑_j v_j σ(y_jᵀx + θ_j)`. -/
theorem exists_finiteNetworkOnCube_approx
    {σ : ℝ → ℝ} (hσ : Continuous σ)
    (h_dense : Dense (networkSubmoduleOnCube σ n hσ : Set C(unitCube n, ℝ)))
    (f : C(unitCube n, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (v : Fin N → ℝ) (y : Fin N → Fin n → ℝ) (θ : Fin N → ℝ),
      ‖f - finiteNetworkOnCube σ hσ v y θ‖ < ε := by
  -- Density means `f` is in the closure of the network submodule.
  have hf_closure : f ∈ closure (networkSubmoduleOnCube σ n hσ : Set C(unitCube n, ℝ)) :=
    h_dense f
  -- In a metric (hence normed) space, closure membership gives points arbitrarily close.
  rw [Metric.mem_closure_iff] at hf_closure
  obtain ⟨g, hg_mem, hg_dist⟩ := hf_closure ε hε
  -- `g` is in the network submodule, hence an explicit finite network sum.
  have hg_mem' : g ∈ networkSubmoduleOnCube σ n hσ := hg_mem
  rw [mem_networkSubmoduleOnCube_iff σ hσ g] at hg_mem'
  obtain ⟨N, v, y, θ, hg_eq⟩ := hg_mem'
  refine ⟨N, v, y, θ, ?_⟩
  rw [hg_eq] at hg_dist
  -- `dist f g = ‖f - g‖` in a normed additive group.
  rw [dist_eq_norm] at hg_dist
  exact hg_dist

end CybenkoApproximation
