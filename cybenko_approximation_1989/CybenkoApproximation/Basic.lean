module

public import Mathlib

/-!
# Cybenko (1989), "Approximation by superpositions of a sigmoidal function": basic definitions

This file formalizes the basic objects of

* George Cybenko, *Approximation by Superpositions of a Sigmoidal Function*,
  Mathematics of Control, Signals, and Systems 2 (1989), 303–314.

Section 2 of the paper introduces the unit cube `I_n = [0,1]ⁿ`, the ridge maps
`x ↦ σ (yᵀx + θ)` built from an activation function `σ : ℝ → ℝ`, a weight vector
`y ∈ ℝⁿ` and a threshold `θ ∈ ℝ`, and the class of finite network sums
`G(x) = ∑_{j=1}^N v_j σ (y_jᵀx + θ_j)` whose uniform density in `C(I_n)` is the
subject of the paper's main theorems.

We represent vectors in `ℝⁿ` as functions `Fin n → ℝ`; the paper's inner product
`yᵀx` is `∑ i, y i * x i`.  Two parallel developments are provided:

* **plain functions** on all of `ℝⁿ`: `ridge`, `networkSubmodule σ n` (the span of
  all ridge maps in `(Fin n → ℝ) → ℝ`), and `finiteNetwork`;
* **continuous maps on the cube**: `ridgeOnCube`, `networkSubmoduleOnCube σ n hσ`
  (the span of the continuous ridge maps in `C(unitCube n, ℝ)` — the submodule
  whose density in the uniform norm is Cybenko's Theorem 1), and
  `finiteNetworkOnCube`.

`mem_networkSubmodule_iff` and `mem_networkSubmoduleOnCube_iff` show that the
elements of each span are exactly the explicit finite network sums.

The sigmoidal/discriminatory predicates on `σ`, the measure-theoretic
(Hahn–Banach / Riesz) argument, and the density theorems themselves live in the
`Sigmoidal`, `Measure` and `Density` modules, which are owned by other agents
and are intentionally not part of this file.
-/

@[expose] public section

namespace CybenkoApproximation

variable {n : ℕ}

/-- The unit cube `K = [0,1]ⁿ` of Cybenko's paper (his `I_n`), as a set of
vectors `Fin n → ℝ`: the product of the interval `[0,1]` over all coordinates. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1

@[simp] theorem mem_unitCube_iff {x : Fin n → ℝ} :
    x ∈ unitCube n ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitCube, Set.mem_pi]
  simp

/-- The unit cube is nonempty: the zero vector lies in it. -/
theorem unitCube_nonempty (n : ℕ) : (unitCube n).Nonempty := by
  refine ⟨fun _ => 0, ?_⟩
  simp [mem_unitCube_iff, Set.mem_Icc]

/-- The unit cube `K = [0,1]ⁿ` is compact (a finite product of compact
intervals), so `C(K, ℝ)` carries the uniform norm used in Cybenko's theorems. -/
theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  rw [unitCube]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- A **ridge map** `x ↦ σ (yᵀx + θ)` in the sense of Cybenko's Section 2:
the activation `σ` applied to the affine functional `x ↦ ∑ i, y i * x i + θ`.
This is a plain function on all of `ℝⁿ`; see `continuous_ridge` for continuity
and `ridgeOnCube` for its restriction to the unit cube as a continuous map. -/
def ridge (σ : ℝ → ℝ) (y : Fin n → ℝ) (θ : ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => σ (∑ i, y i * x i + θ)

/-- The **network submodule** on plain functions: the `ℝ`-linear span of all ridge
maps inside the vector space `(Fin n → ℝ) → ℝ` of scalar functions on `ℝⁿ`.  By
`mem_networkSubmodule_iff` its elements are exactly the finite network sums of
Cybenko's main theorem.  For the submodule of continuous maps on the cube see
`networkSubmoduleOnCube`. -/
def networkSubmodule (σ : ℝ → ℝ) (n : ℕ) : Submodule ℝ ((Fin n → ℝ) → ℝ) :=
  Submodule.span ℝ {f | ∃ (y : Fin n → ℝ) (θ : ℝ), f = ridge σ y θ}

/-- An explicit **finite network sum** `G(x) = ∑ j, v j * σ (y_jᵀx + θ_j)` over a
finite index type `ι` — the superpositions of a sigmoidal function whose
density in `C(I_n)` is Cybenko's main theorem (his equation for `G(x)` in
Section 2, with `v j` the output weights, `y j` the weight vectors and
`θ j` the thresholds). -/
def finiteNetwork (σ : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (y : ι → Fin n → ℝ) (θ : ι → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => ∑ j, v j * ridge σ (y j) (θ j) x

/-- Every ridge map lies in the network submodule. -/
theorem ridge_mem_networkSubmodule (σ : ℝ → ℝ) (y : Fin n → ℝ) (θ : ℝ) :
    ridge σ y θ ∈ networkSubmodule σ n :=
  Submodule.subset_span ⟨y, θ, rfl⟩

/-- Every explicit finite network sum lies in the network submodule. -/
theorem finiteNetwork_mem_networkSubmodule (σ : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (y : ι → Fin n → ℝ) (θ : ι → ℝ) :
    finiteNetwork σ v y θ ∈ networkSubmodule σ n := by
  have h_eq : finiteNetwork σ v y θ = ∑ j, v j • ridge σ (y j) (θ j) := by
    ext x
    simp [finiteNetwork, Pi.smul_apply, smul_eq_mul]
  rw [h_eq]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  exact ridge_mem_networkSubmodule σ (y j) (θ j)

/-- The elements of the network submodule are **exactly** the explicit finite
network sums: every `f` in the span of the ridge maps can be written as
`f = finiteNetwork σ v y θ` for some `N : ℕ` and weights `v`, `y`, `θ` indexed
by `Fin N`, and conversely every such finite sum lies in the span. -/
theorem mem_networkSubmodule_iff (σ : ℝ → ℝ) (f : (Fin n → ℝ) → ℝ) :
    f ∈ networkSubmodule σ n ↔
      ∃ (N : ℕ) (v : Fin N → ℝ) (y : Fin N → Fin n → ℝ) (θ : Fin N → ℝ),
        f = finiteNetwork σ v y θ := by
  constructor
  · intro hf
    unfold networkSubmodule at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨y, θ, rfl⟩
      refine ⟨1, fun _ => 1, fun _ => y, fun _ => θ, ?_⟩
      ext x
      simp [finiteNetwork]
    | zero =>
      refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
      ext x
      simp [finiteNetwork]
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨N, v, yv, θv, rfl⟩
      rcases ihy with ⟨M, v', y', θ', rfl⟩
      refine ⟨N + M, Fin.addCases v v', Fin.addCases yv y', Fin.addCases θv θ', ?_⟩
      ext x
      simp [finiteNetwork, Fin.sum_univ_add]
    | smul a x _ ih =>
      rcases ih with ⟨N, v, y, θ, rfl⟩
      refine ⟨N, fun j => a * v j, y, θ, ?_⟩
      ext x
      simp [finiteNetwork, Finset.mul_sum, mul_assoc, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨N, v, y, θ, rfl⟩
    exact finiteNetwork_mem_networkSubmodule σ v y θ

/-- A ridge map is continuous whenever the activation `σ` is continuous. -/
theorem continuous_ridge {σ : ℝ → ℝ} (hσ : Continuous σ) (y : Fin n → ℝ) (θ : ℝ) :
    Continuous (ridge σ y θ) := by
  unfold ridge
  refine hσ.comp ?_
  fun_prop

/-- An explicit finite network sum is continuous whenever `σ` is continuous:
each summand `x ↦ v j * ridge σ (y j) (θ j) x` is continuous by
`continuous_ridge`, and a finite sum of continuous maps is continuous. -/
theorem continuous_finiteNetwork {σ : ℝ → ℝ} (hσ : Continuous σ) {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (y : ι → Fin n → ℝ) (θ : ι → ℝ) :
    Continuous (finiteNetwork σ v y θ) := by
  unfold finiteNetwork
  refine continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul (continuous_ridge hσ (y j) (θ j))

/-- A continuous ridge map restricted to the unit cube `K`, viewed as an
element of `C(K, ℝ)` — the space in which Cybenko's density theorems are
stated (uniform approximation on the compact cube). -/
def ridgeOnCube {σ : ℝ → ℝ} (hσ : Continuous σ) (y : Fin n → ℝ) (θ : ℝ) :
    C(unitCube n, ℝ) where
  toFun x := ridge σ y θ x.1
  continuous_toFun := (continuous_ridge hσ y θ).comp continuous_subtypeVal

@[simp] theorem ridgeOnCube_apply {σ : ℝ → ℝ} (hσ : Continuous σ) (y : Fin n → ℝ) (θ : ℝ)
    (x : unitCube n) : ridgeOnCube hσ y θ x = ridge σ y θ x.1 := rfl

/-- The **network submodule on the cube**: the `ℝ`-linear span of the continuous
ridge maps `ridgeOnCube hσ y θ` inside `C(unitCube n, ℝ)`.  This is the
submodule whose density in `C(K, ℝ)` with the uniform norm is the statement of
Cybenko's Theorem 1.  It requires the continuity hypothesis `hσ` on the
activation, since its generators are continuous maps. -/
def networkSubmoduleOnCube (σ : ℝ → ℝ) (n : ℕ) (hσ : Continuous σ) :
    Submodule ℝ C(unitCube n, ℝ) :=
  Submodule.span ℝ {f | ∃ (y : Fin n → ℝ) (θ : ℝ), f = ridgeOnCube hσ y θ}

/-- Every continuous ridge map on the cube lies in the network submodule on the
cube. -/
theorem ridgeOnCube_mem_networkSubmoduleOnCube (σ : ℝ → ℝ) (hσ : Continuous σ)
    (y : Fin n → ℝ) (θ : ℝ) :
    ridgeOnCube hσ y θ ∈ networkSubmoduleOnCube σ n hσ :=
  Submodule.subset_span ⟨y, θ, rfl⟩

/-- An explicit **finite network sum on the cube**: the function
`x ↦ ∑ j, v j * σ (y_jᵀx + θ_j)` restricted to `K = [0,1]ⁿ`, viewed as an
element of `C(K, ℝ)`.  Its continuity follows from `continuous_finiteNetwork`. -/
def finiteNetworkOnCube (σ : ℝ → ℝ) (hσ : Continuous σ) {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (y : ι → Fin n → ℝ) (θ : ι → ℝ) : C(unitCube n, ℝ) where
  toFun x := finiteNetwork σ v y θ x.1
  continuous_toFun := (continuous_finiteNetwork hσ v y θ).comp continuous_subtypeVal

@[simp] theorem finiteNetworkOnCube_apply (σ : ℝ → ℝ) (hσ : Continuous σ) {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (y : ι → Fin n → ℝ) (θ : ι → ℝ) (x : unitCube n) :
    finiteNetworkOnCube σ hσ v y θ x = finiteNetwork σ v y θ x.1 := rfl

/-- The explicit summation formula for a finite network sum on the cube:
`G(x) = ∑ j, v j * σ (∑ i, y j i * x i + θ j)` for `x ∈ K`. -/
theorem finiteNetworkOnCube_apply_eq_sum (σ : ℝ → ℝ) (hσ : Continuous σ) {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (y : ι → Fin n → ℝ) (θ : ι → ℝ) (x : unitCube n) :
    finiteNetworkOnCube σ hσ v y θ x = ∑ j, v j * σ (∑ i, y j i * x.1 i + θ j) := by
  simp [finiteNetwork, ridge]

/-- The finite network sum on the cube is continuous (it is an element of
`C(K, ℝ)` by construction). -/
theorem continuous_finiteNetworkOnCube (σ : ℝ → ℝ) (hσ : Continuous σ) {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (y : ι → Fin n → ℝ) (θ : ι → ℝ) :
    Continuous (fun x : unitCube n => finiteNetwork σ v y θ x.1) :=
  (finiteNetworkOnCube σ hσ v y θ).continuous_toFun

/-- A finite network sum on the cube is exactly the corresponding finite linear
combination of continuous ridge maps: `finiteNetworkOnCube σ hσ v y θ` equals
`∑ j, v j • ridgeOnCube hσ (y j) (θ j)` in `C(K, ℝ)`. -/
theorem finiteNetworkOnCube_eq_sum (σ : ℝ → ℝ) (hσ : Continuous σ) {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (y : ι → Fin n → ℝ) (θ : ι → ℝ) :
    finiteNetworkOnCube σ hσ v y θ = ∑ j, v j • ridgeOnCube hσ (y j) (θ j) := by
  ext x
  simp [finiteNetwork, smul_eq_mul]

/-- Every explicit finite network sum on the cube lies in the network submodule
on the cube. -/
theorem finiteNetworkOnCube_mem_networkSubmoduleOnCube (σ : ℝ → ℝ) (hσ : Continuous σ)
    {ι : Type*} [Fintype ι] (v : ι → ℝ) (y : ι → Fin n → ℝ) (θ : ι → ℝ) :
    finiteNetworkOnCube σ hσ v y θ ∈ networkSubmoduleOnCube σ n hσ := by
  rw [finiteNetworkOnCube_eq_sum]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  exact ridgeOnCube_mem_networkSubmoduleOnCube σ hσ (y j) (θ j)

/-- The elements of the network submodule on the cube are **exactly** the
explicit finite network sums on the cube: every `f ∈ C(K, ℝ)` in the span of the
continuous ridge maps can be written as `f = finiteNetworkOnCube σ hσ v y θ` for
some `N : ℕ` and weights indexed by `Fin N`, and conversely. -/
theorem mem_networkSubmoduleOnCube_iff (σ : ℝ → ℝ) (hσ : Continuous σ) (f : C(unitCube n, ℝ)) :
    f ∈ networkSubmoduleOnCube σ n hσ ↔
      ∃ (N : ℕ) (v : Fin N → ℝ) (y : Fin N → Fin n → ℝ) (θ : Fin N → ℝ),
        f = finiteNetworkOnCube σ hσ v y θ := by
  constructor
  · intro hf
    unfold networkSubmoduleOnCube at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨y, θ, rfl⟩
      refine ⟨1, fun _ => 1, fun _ => y, fun _ => θ, ?_⟩
      ext x
      simp [finiteNetwork, ridge]
    | zero =>
      refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
      ext x
      simp [finiteNetwork]
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨N, v, yv, θv, rfl⟩
      rcases ihy with ⟨M, v', y', θ', rfl⟩
      refine ⟨N + M, Fin.addCases v v', Fin.addCases yv y', Fin.addCases θv θ', ?_⟩
      ext x
      simp [finiteNetwork, Fin.sum_univ_add]
    | smul a x _ ih =>
      rcases ih with ⟨N, v, y, θ, rfl⟩
      refine ⟨N, fun j => a * v j, y, θ, ?_⟩
      ext x
      simp [finiteNetwork, Finset.mul_sum, mul_assoc, smul_eq_mul]
  · rintro ⟨N, v, y, θ, rfl⟩
    exact finiteNetworkOnCube_mem_networkSubmoduleOnCube σ hσ v y θ

end CybenkoApproximation
