module

public import Mathlib

/-!
# Hornik, Stinchcombe & White (1989), "Multilayer Feedforward Networks are Universal Approximators": basic definitions

This file formalizes the basic objects of

* Kurt Hornik, Maxwell Stinchcombe, and Halbert White,
  *Multilayer Feedforward Networks are Universal Approximators*,
  Neural Networks 2 (1989), 359–366.

Section 2 of the paper introduces affine functions `A^r` on `ℝ^r`, the classes
`Σ'(G)` and `ΣΠ'(G)` of single-hidden-layer network output functions built from
an activation `G : ℝ → ℝ`, squashing functions, and the metrics used to state
the universal approximation theorems.

We represent vectors in `ℝ^r` as functions `Fin r → ℝ`, matching the Cybenko
formalization in this repository.  The main definitions are:

* `affineMap` — an affine function `x ↦ w·x + b` on `ℝ^r` (Definition 2.1);
* `sigmaNetwork` — an explicit finite sum `∑ βⱼ · G(Aⱼ(x))` (Definition 2.2);
* `sigmaPiNetwork` — an explicit finite sum of products `∑ βⱼ · ∏ₖ G(Aⱼₖ(x))`
  (Definition 2.4);
* `sigmaClass` / `sigmaPiClass` — the full function classes `Σ'(G)` / `ΣΠ'(G)`
  as sets of functions `(Fin r → ℝ) → ℝ`;
* `IsSquashing` — the squashing function predicate (Definition 2.3);
* `UniformDenseOnCompacta` — uniform density on all compact subsets (Definition 2.7);
* `rhoMu` — the `ρ_μ` metric on measurable functions (Definition 2.9).
-/

@[expose] public section

namespace HornikApproximation

open Filter Set Metric
open scoped Topology

variable {r : ℕ}

/-! ## Affine functions (Definition 2.1) -/

/-- An **affine function** `A : ℝ^r → ℝ` of the form `A(x) = w·x + b`,
where `w` is a weight vector in `ℝ^r` and `b` is a bias scalar.
This is Definition 2.1 of the paper (`A^r` is the set of all such functions). -/
def affineMap (w : Fin r → ℝ) (b : ℝ) : (Fin r → ℝ) → ℝ :=
  fun x => (∑ i, w i * x i) + b

/-- The affine map evaluates to the dot product plus bias. -/
@[simp] theorem affineMap_apply (w : Fin r → ℝ) (b : ℝ) (x : Fin r → ℝ) :
    affineMap w b x = (∑ i, w i * x i) + b := rfl

/-- An affine map is continuous. -/
theorem continuous_affineMap (w : Fin r → ℝ) (b : ℝ) : Continuous (affineMap w b) := by
  unfold affineMap
  fun_prop

/-- An affine map is measurable. -/
theorem measurable_affineMap (w : Fin r → ℝ) (b : ℝ) : Measurable (affineMap w b) :=
  (continuous_affineMap w b).measurable

/-! ## Σ networks: sums of activations (Definition 2.2) -/

/-- An explicit **Σ network** (single hidden layer feedforward network):
`f(x) = ∑_{j} β_j · G(A_j(x))` where each `A_j` is an affine map.
This is an element of `Σ'(G)` from Definition 2.2, with `β_j` the output weights
and `A_j` the affine pre-activations at each hidden unit. -/
def sigmaNetwork (G : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (β : ι → ℝ) (A : ι → (Fin r → ℝ) → ℝ) : (Fin r → ℝ) → ℝ :=
  fun x => ∑ j, β j * G (A j x)

/-- The explicit summation formula for a Σ network. -/
@[simp] theorem sigmaNetwork_apply (G : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (β : ι → ℝ) (A : ι → (Fin r → ℝ) → ℝ) (x : Fin r → ℝ) :
    sigmaNetwork G β A x = ∑ j, β j * G (A j x) := rfl

/-- A Σ network built from affine pre-activations. -/
def sigmaNetworkAffine (G : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (β : ι → ℝ) (w : ι → Fin r → ℝ) (b : ι → ℝ) : (Fin r → ℝ) → ℝ :=
  sigmaNetwork G β (fun j => affineMap (w j) (b j))

/-- A Σ network with affine pre-activations and continuous `G` is continuous. -/
theorem continuous_sigmaNetworkAffine {G : ℝ → ℝ} (hG : Continuous G) {ι : Type*} [Fintype ι]
    (β : ι → ℝ) (w : ι → Fin r → ℝ) (b : ι → ℝ) :
    Continuous (sigmaNetworkAffine G β w b) := by
  unfold sigmaNetworkAffine sigmaNetwork
  refine continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul (hG.comp (continuous_affineMap (w j) (b j)))

/-- The **Σ class** `Σ'(G)`: the set of all functions `(Fin r → ℝ) → ℝ` that can be
written as a finite Σ network with affine pre-activations.  This is Definition 2.2.
We index by `Fin N` for some `N : ℕ`, matching the paper's `q = 1, 2, ...`. -/
def sigmaClass (G : ℝ → ℝ) (r : ℕ) : Set ((Fin r → ℝ) → ℝ) :=
  {f | ∃ (N : ℕ) (β : Fin N → ℝ) (w : Fin N → Fin r → ℝ) (b : Fin N → ℝ),
    f = sigmaNetworkAffine G β w b}

/-- Every explicit Σ network with affine pre-activations lies in `Σ'(G)`. -/
theorem sigmaNetworkAffine_mem_sigmaClass (G : ℝ → ℝ) {N : ℕ}
    (β : Fin N → ℝ) (w : Fin N → Fin r → ℝ) (b : Fin N → ℝ) :
    sigmaNetworkAffine G β w b ∈ sigmaClass G r := by
  refine ⟨N, β, w, b, rfl⟩

/-! ## ΣΠ networks: sums of products of activations (Definition 2.4) -/

/-- An explicit **ΣΠ network** (sigma-pi network):
`f(x) = ∑_{j} β_j · ∏_{k} G(A_{jk}(x))` where each `A_{jk}` is an affine map.
This is an element of `ΣΠ'(G)` from Definition 2.4.  The inner index type `κ j`
can vary with `j`, allowing each term in the sum to have a different number of
factors in its product. -/
def sigmaPiNetwork (G : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (β : ι → ℝ) (κ : ι → Type*) [∀ j, Fintype (κ j)]
    (A : (j : ι) → κ j → (Fin r → ℝ) → ℝ) : (Fin r → ℝ) → ℝ :=
  fun x => ∑ j, β j * (∏ k, G (A j k x))

/-- The explicit formula for a ΣΠ network. -/
@[simp] theorem sigmaPiNetwork_apply (G : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (β : ι → ℝ) (κ : ι → Type*) [∀ j, Fintype (κ j)]
    (A : (j : ι) → κ j → (Fin r → ℝ) → ℝ) (x : Fin r → ℝ) :
    sigmaPiNetwork G β κ A x = ∑ j, β j * (∏ k, G (A j k x)) := rfl

/-- A ΣΠ network built from affine pre-activations. -/
def sigmaPiNetworkAffine (G : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (β : ι → ℝ) (κ : ι → Type*) [∀ j, Fintype (κ j)]
    (w : (j : ι) → κ j → Fin r → ℝ) (b : (j : ι) → κ j → ℝ) : (Fin r → ℝ) → ℝ :=
  sigmaPiNetwork G β κ (fun j k => affineMap (w j k) (b j k))

/-- A ΣΠ network with affine pre-activations and continuous `G` is continuous. -/
theorem continuous_sigmaPiNetworkAffine {G : ℝ → ℝ} (hG : Continuous G) {ι : Type*} [Fintype ι]
    (β : ι → ℝ) (κ : ι → Type*) [∀ j, Fintype (κ j)]
    (w : (j : ι) → κ j → Fin r → ℝ) (b : (j : ι) → κ j → ℝ) :
    Continuous (sigmaPiNetworkAffine G β κ w b) := by
  unfold sigmaPiNetworkAffine sigmaPiNetwork
  refine continuous_finsetSum _ fun j _ => ?_
  refine Continuous.mul continuous_const ?_
  refine continuous_finsetProd _ fun k _ => ?_
  exact hG.comp (continuous_affineMap (w j k) (b j k))

/-- The **ΣΠ class** `ΣΠ'(G)`: the set of all functions `(Fin r → ℝ) → ℝ` that can be
written as a finite ΣΠ network with affine pre-activations.  This is Definition 2.4.
We use a single finite index type `Fin N` for the outer sum and `Fin (l j)` for each
inner product, where `l : Fin N → ℕ` gives the number of factors per term. -/
def sigmaPiClass (G : ℝ → ℝ) (r : ℕ) : Set ((Fin r → ℝ) → ℝ) :=
  {f | ∃ (N : ℕ) (β : Fin N → ℝ) (l : Fin N → ℕ)
    (w : (j : Fin N) → Fin (l j) → Fin r → ℝ) (b : (j : Fin N) → Fin (l j) → ℝ),
    f = sigmaPiNetworkAffine G β (fun j => Fin (l j)) w b}

/-- Every explicit ΣΠ network with affine pre-activations lies in `ΣΠ'(G)`. -/
theorem sigmaPiNetworkAffine_mem_sigmaPiClass (G : ℝ → ℝ) {N : ℕ}
    (β : Fin N → ℝ) (l : Fin N → ℕ)
    (w : (j : Fin N) → Fin (l j) → Fin r → ℝ) (b : (j : Fin N) → Fin (l j) → ℝ) :
    sigmaPiNetworkAffine G β (fun j => Fin (l j)) w b ∈ sigmaPiClass G r := by
  refine ⟨N, β, l, w, b, rfl⟩

/-- Every Σ network is also a ΣΠ network (with singleton products).
This formalizes the paper's remark that Σ networks are the special case of
ΣΠ networks where `l_j = 1` for all `j`. -/
theorem sigmaClass_subset_sigmaPiClass (G : ℝ → ℝ) (r : ℕ) :
    sigmaClass G r ⊆ sigmaPiClass G r := by
  intro f hf
  rcases hf with ⟨N, β, w, b, rfl⟩
  -- Use l j = 1 (singleton product) for each j
  refine ⟨N, β, fun _ => 1,
    fun j _ => w j, fun j _ => b j, ?_⟩
  ext x
  simp [sigmaNetworkAffine, sigmaPiNetworkAffine, sigmaNetwork, sigmaPiNetwork]

/-! ## Squashing functions (Definition 2.3) -/

/-- A function `Ψ : ℝ → ℝ` is a **squashing function** if:
1. It maps into `[0,1]`: `∀ x, Ψ x ∈ Set.Icc (0 : ℝ) 1`
2. It is non-decreasing: `Monotone Ψ`
3. `Ψ(λ) → 1` as `λ → +∞`
4. `Ψ(λ) → 0` as `λ → -∞`

This is Definition 2.3 of the paper.  Note that squashing functions are
automatically Borel measurable (a monotone function has at most countably
many discontinuities). -/
def IsSquashing (Ψ : ℝ → ℝ) : Prop :=
  (∀ x, Ψ x ∈ Set.Icc (0 : ℝ) 1) ∧
  Monotone Ψ ∧
  Filter.Tendsto Ψ Filter.atTop (𝓝 1) ∧
  Filter.Tendsto Ψ Filter.atBot (𝓝 0)

/-- A squashing function is bounded between 0 and 1. -/
theorem IsSquashing.zero_le {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) (x : ℝ) : 0 ≤ Ψ x :=
  (hΨ.1 x).1

/-- A squashing function is bounded between 0 and 1. -/
theorem IsSquashing.le_one {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) (x : ℝ) : Ψ x ≤ 1 :=
  (hΨ.1 x).2

/-- A squashing function is monotone non-decreasing. -/
theorem IsSquashing.monotone {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) : Monotone Ψ :=
  hΨ.2.1

/-- A squashing function tends to 1 at `+∞`. -/
theorem IsSquashing.tendsto_atTop {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) :
    Filter.Tendsto Ψ Filter.atTop (𝓝 1) :=
  hΨ.2.2.1

/-- A squashing function tends to 0 at `-∞`. -/
theorem IsSquashing.tendsto_atBot {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) :
    Filter.Tendsto Ψ Filter.atBot (𝓝 0) :=
  hΨ.2.2.2

/-- A squashing function is nonnegative everywhere. -/
theorem IsSquashing.nonneg {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) : 0 ≤ Ψ := by
  intro x; exact hΨ.zero_le x

/-- A squashing function is bounded above by 1. -/
theorem IsSquashing.le_one' {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) : Ψ ≤ fun _ => 1 := by
  intro x; exact hΨ.le_one x

/-- A monotone function on `ℝ` is Borel measurable.
This follows from the fact that a monotone function has at most countably
many discontinuities, and monotone functions are measurable.
Mathlib provides `Monotone.measurable`. -/
theorem IsSquashing.measurable {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) : Measurable Ψ :=
  hΨ.monotone.measurable

/-- A squashing function is nonconstant: it takes values arbitrarily close to 0
and to 1, so there exist `a`, `b` with `Ψ a ≠ Ψ b`. -/
theorem IsSquashing.exists_ne {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) : ∃ a b, Ψ a ≠ Ψ b := by
  have htop := hΨ.tendsto_atTop
  have hbot := hΨ.tendsto_atBot
  -- Near +∞, Ψ is close to 1; near -∞, Ψ is close to 0.
  have htop' : ∀ᶠ x in Filter.atTop, (1/2 : ℝ) < Ψ x ∧ Ψ x < 2 :=
    htop.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hbot' : ∀ᶠ x in Filter.atBot, (-1 : ℝ) < Ψ x ∧ Ψ x < 1/2 :=
    hbot.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  rcases htop'.exists with ⟨a, ha⟩
  rcases hbot'.exists with ⟨b, hb⟩
  refine ⟨a, b, ?_⟩
  rcases ha with ⟨ha_low, ha_high⟩
  rcases hb with ⟨hb_low, hb_high⟩
  linarith

/-! ## Function classes (Definition 2.5) -/

/-- The class `C^r` of continuous functions from `ℝ^r` to `ℝ`. -/
def continuousClass (r : ℕ) : Set ((Fin r → ℝ) → ℝ) :=
  {f | Continuous f}

/-- The class `M^r` of Borel measurable functions from `ℝ^r` to `ℝ`. -/
def measurableClass (r : ℕ) : Set ((Fin r → ℝ) → ℝ) :=
  {f | Measurable f}

/-- Continuous functions are measurable: `C^r ⊆ M^r`. -/
theorem continuousClass_subset_measurableClass (r : ℕ) :
    continuousClass r ⊆ measurableClass r := by
  intro f hf
  exact hf.measurable

/-! ## Uniform density on compacta (Definition 2.7) -/

/-- A set `S` of functions `(Fin r → ℝ) → ℝ` is **uniformly dense on compacta**
in a set `T` if for every compact `K ⊆ ℝ^r`, every `f ∈ T`, and every `ε > 0`,
there exists `g ∈ S` such that `sup_{x ∈ K} |g(x) - f(x)| < ε`.

This is Definition 2.7 of the paper. -/
def UniformDenseOnCompacta {r : ℕ} (S T : Set ((Fin r → ℝ) → ℝ)) : Prop :=
  ∀ (K : Set (Fin r → ℝ)), IsCompact K →
  ∀ f ∈ T, ∀ ε > 0,
    ∃ g ∈ S, ∀ x ∈ K, |g x - f x| < ε

/-- If `S` is uniformly dense on compacta in `T'` and `T ⊆ T'`, then `S` is
uniformly dense on compacta in `T`. -/
theorem UniformDenseOnCompacta.mono_right {r : ℕ} {S T T' : Set ((Fin r → ℝ) → ℝ)}
    (h : UniformDenseOnCompacta S T') (hst : T ⊆ T') :
    UniformDenseOnCompacta S T := by
  intro K hK f hf ε hε
  exact h K hK f (hst hf) ε hε

/-! ## The `ρ_μ` metric (Definition 2.9) -/

open MeasureTheory

/-- The **`ρ_μ` metric** on measurable functions, given a probability measure `μ`
on `(ℝ^r, B^r)`:
`ρ_μ(f, g) = inf {ε > 0 : μ {x : |f(x) - g(x)| > ε} < ε}`.

This is Definition 2.9 of the paper.  Two functions are close in this metric
if there is only a small probability that they differ significantly.
`ρ_μ`-convergence is equivalent to convergence in probability (or measure).

We define this as a function returning an `ℝ` (the infimum).  The set is nonempty
for measurable `f`, `g` because for sufficiently large `ε` the set
`{|f - g| > ε}` has measure zero.  Properties of `ρ_μ` are developed in
`Metrics.lean`. -/
noncomputable def rhoMu {r : ℕ} (μ : Measure (Fin r → ℝ)) [IsProbabilityMeasure μ]
    (f g : (Fin r → ℝ) → ℝ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ (μ {x | ε < |f x - g x|}).toReal < ε}

end HornikApproximation
