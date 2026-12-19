module

public import HornikApproximation.Basic
public import HornikApproximation.Squashing

/-!
# Hornik (1989): approximation lemmas (A.2–A.5)

This file develops the technical lemmas from the appendix of

* Kurt Hornik, Maxwell Stinchcombe, and Halbert White,
  *Multilayer Feedforward Networks are Universal Approximators*,
  Neural Networks 2 (1989), 359–366.

The lemmas extend the universal approximation results from continuous
activations to arbitrary squashing functions (Lemma A.2) and from ΣΠ
networks to Σ networks (Lemmas A.3–A.5).

## Contents

This file proves the following building blocks:

* **One-dimensional Σ networks** (`affineMapℝ`, `sigmaNetworkℝ`, `sigmaClassℝ`)
  — the class `Σ'(Ψ)` for functions `ℝ → ℝ`, used in Lemmas A.2–A.3.
* **Affine map construction** (`exists_affineMapℝ_eq`, `exists_affineMapℝ_inc`)
  — given two points and target values, construct an affine map hitting them.
* **Step function approximation** (`exists_steep_squashing`, `exists_smoothed_step`)
  — a steeply scaled squashing function approximates a step function.
* **Composition with affine maps** (`sigmaClassℝ_comp_affine`)
  — composing a 1D Σ network with an affine map on `ℝ^r` gives an r-D Σ network.
* **Cosine product identity** (`cos_mul_cos`)
  — `cos(a)·cos(b) = ½[cos(a+b) + cos(a-b)]`, used in Lemma A.5.
* **Intermediate value helpers** (`exists_eq_of_ivt`, `exists_between`)
  — strict IVT for continuous functions.

## Remaining work (documented below)

The main theorems A.2–A.5 are stated with detailed proof sketches in the
comments at the end of this file.  Their complete formalization requires:

* `exists_threshold_sequence` — constructing the partition points `r_j` where
  `F(r_j) = j/Q` using the intermediate value theorem (see comment below).
* The error analysis for Lemma A.2 (case analysis on the position of `x`
  relative to the thresholds).
* The cosine squasher construction (Gallant & White 1988) for Lemma A.3.
* Theorem 2.1 (Stone-Weierstrass) from `StoneWeierstrass.lean` for Lemma A.5.
-/

@[expose] public section

namespace HornikApproximation

open Filter Set Metric
open scoped Topology

variable {r : ℕ}

/-! ## One-dimensional Σ networks (for Lemmas A.2–A.3) -/

/-- An affine map on `ℝ`: `x ↦ a*x + b`. -/
def affineMapℝ (a b : ℝ) : ℝ → ℝ := fun x => a * x + b

@[simp] theorem affineMapℝ_apply (a b x : ℝ) : affineMapℝ a b x = a * x + b := rfl

theorem continuous_affineMapℝ (a b : ℝ) : Continuous (affineMapℝ a b) := by
  unfold affineMapℝ; fun_prop

/-- An explicit one-dimensional Σ network: `f(x) = ∑_j β_j · Ψ(a_j*x + b_j)`. -/
def sigmaNetworkℝ (Ψ : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (β : ι → ℝ) (a b : ι → ℝ) : ℝ → ℝ :=
  fun x => ∑ j, β j * Ψ (a j * x + b j)

@[simp] theorem sigmaNetworkℝ_apply (Ψ : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (β : ι → ℝ) (a b : ι → ℝ) (x : ℝ) :
    sigmaNetworkℝ Ψ β a b x = ∑ j, β j * Ψ (a j * x + b j) := rfl

/-- The one-dimensional Σ class `Σ'(Ψ)`: functions `ℝ → ℝ` expressible as a
finite Σ network with activation `Ψ`. -/
def sigmaClassℝ (Ψ : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ (N : ℕ) (β : Fin N → ℝ) (a b : Fin N → ℝ), f = sigmaNetworkℝ Ψ β a b}

/-- Every explicit one-dimensional Σ network lies in `Σ'(Ψ)`. -/
theorem sigmaNetworkℝ_mem_sigmaClassℝ (Ψ : ℝ → ℝ) {N : ℕ}
    (β : Fin N → ℝ) (a b : Fin N → ℝ) :
    sigmaNetworkℝ Ψ β a b ∈ sigmaClassℝ Ψ := by
  refine ⟨N, β, a, b, rfl⟩

/-- `Σ'(Ψ)` is closed under scalar multiplication. -/
theorem sigmaClassℝ_smul {Ψ : ℝ → ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : f ∈ sigmaClassℝ Ψ) : c • f ∈ sigmaClassℝ Ψ := by
  rcases hf with ⟨N, β, a, b, rfl⟩
  refine ⟨N, fun j => c * β j, a, b, ?_⟩
  ext x
  simp [sigmaNetworkℝ, Finset.mul_sum, smul_eq_mul, mul_assoc]

/-! ## Helper lemmas: affine maps on `ℝ` -/

/-- Given two distinct points `x₁ ≠ x₂` and two target values `y₁`, `y₂`,
there exists an affine map `a*x + b` mapping `x₁` to `y₁` and `x₂` to `y₂`. -/
theorem exists_affineMapℝ_eq {x₁ x₂ y₁ y₂ : ℝ} (h : x₁ ≠ x₂) :
    ∃ a b : ℝ, affineMapℝ a b x₁ = y₁ ∧ affineMapℝ a b x₂ = y₂ := by
  set a := (y₂ - y₁) / (x₂ - x₁) with ha
  set b := y₁ - a * x₁ with hb
  refine ⟨a, b, ?_, ?_⟩
  · dsimp [affineMapℝ, b]
    ring
  · dsimp [affineMapℝ, a, b]
    field_simp [sub_ne_zero.mpr h]
    ring

/-- Given `x₁ < x₂` and `M > 0`, there exists a strictly increasing affine map
sending `x₁` to `-M` and `x₂` to `M`. -/
theorem exists_affineMapℝ_inc {x₁ x₂ M : ℝ} (hlt : x₁ < x₂) (hM : M > 0) :
    ∃ a b : ℝ, a > 0 ∧ affineMapℝ a b x₁ = -M ∧ affineMapℝ a b x₂ = M := by
  have hne : x₁ ≠ x₂ := by linarith
  rcases exists_affineMapℝ_eq hne (y₁ := -M) (y₂ := M) with ⟨a, b, h1, h2⟩
  have ha_pos : a > 0 := by
    have hsub : a * (x₂ - x₁) = 2 * M := by
      dsimp [affineMapℝ] at h1 h2
      linarith
    have hpos_prod : 0 < a * (x₂ - x₁) := by
      rw [hsub]
      linarith
    have hpos_denom : 0 < x₂ - x₁ := sub_pos.mpr hlt
    by_contra! hle
    -- hle : a ≤ 0
    have hnonpos : a * (x₂ - x₁) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (by linarith)
    linarith
  exact ⟨a, b, ha_pos, h1, h2⟩

/-! ## Step function approximation by squashing functions -/

/-- For any squashing function `Ψ`, any `ε > 0`, and any `δ > 0`,
there exists `M > 0` such that `Ψ(M*x) < ε` for all `x ≤ -δ` and
`Ψ(M*x) > 1 - ε` for all `x ≥ δ`.

This says that a steeply scaled squashing function approximates a step
function at 0. -/
theorem exists_steep_squashing {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {ε δ : ℝ}
    (hε : ε > 0) (hδ : δ > 0) :
    ∃ M : ℝ, M > 0 ∧ (∀ x ≤ -δ, Ψ (M * x) < ε) ∧ (∀ x ≥ δ, 1 - ε < Ψ (M * x)) := by
  rcases hΨ.exists_threshold_ray hε with ⟨K, hKpos, hKneg, hKpos'⟩
  set M := K / δ with hM
  have hMpos : M > 0 := div_pos hKpos hδ
  have hMδ : M * δ = K := by
    dsimp [M]
    field_simp [ne_of_gt hδ]
  have hMnδ : M * (-δ) = -K := by
    dsimp [M]
    field_simp [ne_of_gt hδ]
  refine ⟨M, hMpos, ?_, ?_⟩
  · intro x hx
    have hMx_le : M * x ≤ -K := by
      nlinarith
    have hmono := hΨ.monotone hMx_le
    have hKneg' := hKneg (-K) (le_refl _)
    linarith
  · intro x hx
    have hMx_ge : M * x ≥ K := by
      nlinarith
    have hmono := hΨ.monotone hMx_ge
    have hKpos'' := hKpos' K (le_refl _)
    linarith

/-- For any squashing function `Ψ`, any `a < b`, and any `ε > 0`, there exists a
single-term Σ network `H(x) = Ψ(M*(x - c))` (with `M > 0`) such that
`H(x) < ε` for all `x ≤ a` and `H(x) > 1 - ε` for all `x ≥ b`.

This is a "smoothed step function" that transitions from near 0 to near 1
on the interval `[a, b]`. -/
theorem exists_smoothed_step {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {a b ε : ℝ}
    (hlt : a < b) (hε : ε > 0) :
    ∃ (M c : ℝ), M > 0 ∧ (∀ x ≤ a, Ψ (M * (x - c)) < ε) ∧ (∀ x ≥ b, 1 - ε < Ψ (M * (x - c))) := by
  set δ := (b - a) / 2 with hδ
  have hδpos : δ > 0 := by linarith
  set c := (a + b) / 2 with hc
  rcases exists_steep_squashing hΨ hε hδpos with ⟨M, hMpos, hMneg, hMpos'⟩
  refine ⟨M, c, hMpos, ?_, ?_⟩
  · intro x hx
    have h_xc : x - c ≤ -δ := by
      dsimp [c, δ]
      linarith
    exact hMneg (x - c) h_xc
  · intro x hx
    have h_xc : x - c ≥ δ := by
      dsimp [c, δ]
      linarith
    exact hMpos' (x - c) h_xc

/-- If `h ∈ Σ'(Ψ)` is a one-dimensional Σ network and `A` is an affine map on `ℝ^r`,
then `h ∘ A ∈ Σ'(Ψ)` (as an r-dimensional network).

This is the key composition property used in Lemma A.4: approximating `cos(A_i(x))`
by composing a one-dimensional cosine approximation with the affine map `A_i`. -/
theorem sigmaClassℝ_comp_affine {Ψ : ℝ → ℝ} {h : ℝ → ℝ} (hh : h ∈ sigmaClassℝ Ψ)
    (w : Fin r → ℝ) (b : ℝ) : (h ∘ affineMap w b) ∈ sigmaClass Ψ r := by
  rcases hh with ⟨N, β, a, b', rfl⟩
  refine ⟨N, β, fun j => fun i => a j * w i, fun j => a j * b + b' j, ?_⟩
  ext x
  simp only [sigmaNetworkℝ_apply, sigmaNetworkAffine, sigmaNetwork_apply, affineMap_apply,
    Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h_eq : a j * ((∑ i : Fin r, w i * x i) + b) + b' j =
      (∑ i : Fin r, (a j * w i) * x i) + (a j * b + b' j) := by
    calc
      a j * ((∑ i : Fin r, w i * x i) + b) + b' j
          = a j * (∑ i : Fin r, w i * x i) + a j * b + b' j := by ring
      _ = (∑ i : Fin r, a j * (w i * x i)) + a j * b + b' j := by rw [Finset.mul_sum]
      _ = (∑ i : Fin r, (a j * w i) * x i) + a j * b + b' j := by
        refine congrArg (· + a j * b + b' j) (Finset.sum_congr rfl fun i _ => ?_)
        ring
      _ = (∑ i : Fin r, (a j * w i) * x i) + (a j * b + b' j) := by ring
  rw [h_eq]

/-! ## The product-to-sum identity for cosines -/

/-- The product-to-sum identity for cosines:
`cos(a) * cos(b) = (cos(a+b) + cos(a-b)) / 2`.

This identity is used in Lemma A.5 to rewrite products of cosines as sums,
allowing ΣΠ networks to be approximated by Σ networks. -/
theorem cos_mul_cos (a b : ℝ) : Real.cos a * Real.cos b =
    (Real.cos (a + b) + Real.cos (a - b)) / 2 := by
  rw [Real.cos_add, Real.cos_sub]
  ring

/-! ## Intermediate value theorem helpers -/

/-- Given a continuous function `F` on `ℝ`, `a ≤ b`, and `y` between `F a` and `F b`,
there exists `c ∈ [a,b]` with `F c = y`. -/
theorem exists_eq_of_ivt {F : ℝ → ℝ} (hFcont : Continuous F) {a b y : ℝ}
    (hab : a ≤ b) (hy : y ∈ Set.Icc (F a) (F b)) : ∃ c ∈ Set.Icc a b, F c = y := by
  have h := intermediate_value_Icc hab (hFcont.continuousOn) hy
  rcases h with ⟨c, hc, hc_eq⟩
  exact ⟨c, hc, hc_eq⟩

/-- Given `a < b`, `F a < y < F b`, and `F` continuous, there exists `c ∈ (a,b)`
with `F c = y`.  This is the intermediate value theorem with strict inequalities. -/
theorem exists_between {F : ℝ → ℝ} (hFcont : Continuous F) {a b y : ℝ}
    (hab : a < b) (ha : F a < y) (hb : y < F b) : ∃ c ∈ Set.Ioo a b, F c = y := by
  have hmem : y ∈ Set.Icc (F a) (F b) := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc, hc_eq⟩ := exists_eq_of_ivt hFcont (by linarith) hmem
  rcases hc with ⟨hc_left, hc_right⟩
  have hac : a < c := by
    by_contra! hle
    -- hle : c ≤ a
    have h_eq : c = a := by linarith
    rw [h_eq] at hc_eq
    linarith [ha, hc_eq]
  have hcb : c < b := by
    by_contra! hle
    -- hle : b ≤ c
    have h_eq : c = b := by linarith
    rw [h_eq] at hc_eq
    linarith [hb, hc_eq]
  exact ⟨c, ⟨hac, hcb⟩, hc_eq⟩

/-!
## Main theorems A.2–A.5 (proof sketches)

The following theorems are the main results of this file.  Their complete
formalization is future work; we document the proof strategies here.

### Lemma A.2: extending to arbitrary squashing functions

**Statement**: Let `F` be a continuous squashing function and `Ψ` an arbitrary
squashing function.  For every `ε > 0` there exists `H ∈ Σ'(Ψ)` (one-dimensional)
such that `sup_{t∈ℝ} |F(t) - H(t)| < ε`.

**Proof sketch**:
1. Pick an integer `Q > 0` with `1/Q < ε/2`.
2. Pick `R > 0` large enough so that `F(-R) < 1/Q` and `F(R) > 1 - 1/Q`
   (using `IsSquashing.exists_threshold`).
3. Construct thresholds `-R = r_0 < r_1 < ... < r_Q = R` with `F(r_j) = j/Q`
   for `j = 1,…,Q-1`.  This uses `exists_between` iteratively: given `r_j`,
   since `F(r_j) = j/Q < (j+1)/Q < F(R)`, there exists `r_{j+1} ∈ (r_j, R)`
   with `F(r_{j+1}) = (j+1)/Q`.
4. Pick `M > 0` large enough so that `Ψ(-M) < ε/(2Q)` and `Ψ(M) > 1 - ε/(2Q)`
   (using `IsSquashing.exists_threshold`).
5. For each `j = 0,…,Q-1`, use `exists_affineMapℝ_inc` to get a strictly
   increasing affine map `A_j(x) = a_j*x + b_j` with `A_j(r_j) = -M` and
   `A_j(r_{j+1}) = M`.
6. Set `H(x) = ∑_{j=0}^{Q-1} (1/Q) · Ψ(A_j(x))`.  Then `H ∈ Σ'(Ψ)`.

**Error analysis**: For any `x`:
* If `x ≤ r_0`: all `A_j(x) ≤ -M`, so `Ψ(A_j(x)) < ε/(2Q)`, hence `H(x) < ε/2`.
  Also `F(x) ≤ F(-R) < 1/Q < ε/2`.  So `|F(x)-H(x)| < ε`.
* If `x ≥ r_Q`: all `A_j(x) ≥ M`, so `Ψ(A_j(x)) > 1 - ε/(2Q)`, hence
  `H(x) > 1 - ε/2`.  Also `F(x) ≥ F(R) > 1 - 1/Q > 1 - ε/2`.  So `|F(x)-H(x)| < ε`.
* If `x ∈ [r_k, r_{k+1}]`: for `j < k`, `A_j(x) ≥ M` so `Ψ(A_j(x)) > 1-ε/(2Q)`;
  for `j > k`, `A_j(x) ≤ -M` so `Ψ(A_j(x)) < ε/(2Q)`; for `j = k`,
  `Ψ(A_k(x)) ∈ [0,1]`.  Thus `H(x) ≈ k/Q + (1/Q)Ψ(A_k(x))` while
  `F(x) ∈ [k/Q, (k+1)/Q]`.  The total error is bounded by `1/Q + ε/2 < ε`.

**Remaining formalization**:
* `exists_threshold_sequence`: the iterative construction of `r_j` using
  `exists_between`.  This requires dependent type programming with `Fin`.
* The case analysis in the error bound, particularly finding `k` such that
  `r_k ≤ x < r_{k+1}` for `x ∈ (r_0, r_Q)`.

### Lemma A.3: cosine approximation

**Statement**: For every squashing function `Ψ`, `ε > 0`, and `M > 0`, there exists
`f ∈ Σ'(Ψ)` such that `sup_{t∈[-M,M]} |f(t) - cos(t)| < ε`.

**Proof sketch**:
1. Construct a "cosine squasher" `F` (Gallant & White 1988): a continuous
   squashing function that equals `cos` on `[-π/2, π/2]`, is monotone on `ℝ`,
   and tends to 0 at `-∞` and 1 at `+∞`.
2. For any `M > 0`, by adding/subtracting/scaling shifted copies of `F`,
   construct a continuous squashing function `F_M` that equals `cos` on `[-M, M]`.
3. Apply Lemma A.2 to `F_M` and `Ψ` to get the approximation.

**Remaining formalization**: The cosine squasher construction is non-trivial
(piecewise definition with careful monotonicity proofs).

### Lemma A.4: trigonometric polynomial approximation

**Statement**: Let `g(x) = Σ β_i cos(A_i(x))` with `A_i` affine maps on `ℝ^r`.
For any squashing function `Ψ`, compact `K`, and `ε > 0`, there exists
`f ∈ Σ'(Ψ)` with `sup_{x∈K} |g(x) - f(x)| < ε`.

**Proof sketch**:
1. Since `K` is compact and each `A_i` is continuous, pick `M > 0` such that
   `A_i(K) ⊆ [-M, M]` for all `i`.
2. Apply Lemma A.3 to get `h_i ∈ Σ'(Ψ)` (one-dimensional) approximating `cos`
   on `[-M, M]` within `ε/(N·(‖β‖_∞+1))`.
3. Compose with `A_i` using `sigmaClassℝ_comp_affine`: `h_i ∘ A_i ∈ Σ'(Ψ)`
   approximates `cos ∘ A_i` on `K`.
4. Sum with weights `β_i` to approximate `g`.

**Remaining formalization**: Depends on Lemma A.3.  The composition step uses
`sigmaClassℝ_comp_affine` (proved above).

### Lemma A.5: Σ networks are dense

**Statement**: For every squashing function `Ψ`, `Σ'(Ψ)` is uniformly dense on
compacta in `C'`.

**Proof sketch**:
1. By Theorem 2.1 (`StoneWeierstrass.lean`), for any continuous nonconstant `G`,
   `ΣΠ'(G)` is uniformly dense on compacta in `C'`.
2. Take `G` to be any continuous squashing function.
3. Show `ΣΠ'(G)` is contained in the uniform closure of `Σ'(Ψ)` on compacta:
   using `cos_mul_cos` repeatedly, any product of cosines can be rewritten as
   a sum of cosines.  Since `G` approximates cosine (Lemma A.3), products of `G`
   can be approximated by sums, hence by `Σ'(Ψ)` networks (Lemma A.4).
4. Conclude that `Σ'(Ψ)` is dense.

**Remaining formalization**: Depends on Theorem 2.1 and Lemma A.4.
-/

/-! ## Lemma A.6: composition of dense classes -/

/-- One-dimensional version of `UniformDenseOnCompacta` for functions `ℝ → ℝ`.
A set `S` of functions `ℝ → ℝ` is uniformly dense on compacta in `T` if for every
compact `K ⊆ ℝ`, every `f ∈ T`, and every `ε > 0`, there exists `g ∈ S` with
`sup_{x∈K} |g(x) - f(x)| < ε`. -/
def UniformDenseOnCompactaℝ (S T : Set (ℝ → ℝ)) : Prop :=
  ∀ (K : Set ℝ), IsCompact K →
  ∀ f ∈ T, ∀ ε > 0,
    ∃ g ∈ S, ∀ x ∈ K, |g x - f x| < ε

/-- **Lemma A.6** (Hornik, Stinchcombe & White 1989).

Let `F` be a class of functions `ℝ → ℝ` that is uniformly dense on compacta in `C¹`
(the continuous functions on `ℝ`). Let `G` be a class of functions `ℝ^r → ℝ` that is
uniformly dense on compacta in `C^r`. Then the composition class
`G ∘ F = {f ∘ g : g ∈ G, f ∈ F}` is uniformly dense on compacta in `C^r`.

**Proof**: Given `h ∈ C^r`, compact `K ⊆ ℝ^r`, and `ε > 0`:
1. Pick `g ∈ G` with `sup_{x∈K} |g(x) - h(x)| < ε/2` (by density of `G`).
2. Since `h` is continuous and `K` is compact, `h(K)` is compact, hence bounded.
   Pick `M₁, M₂` with `M₂ ≤ h(x) ≤ M₁` on `K`. Then on `K`,
   `|g(x)| ≤ |g(x) - h(x)| + |h(x)| < ε/2 + max(|M₁|, |M₂|)`.
   Set `M := |M₁| + |M₂| + ε/2`; then `g(K) ⊆ [-M, M] =: S`.
3. `S` is a compact interval. The identity `id : ℝ → ℝ` is continuous, so by
   density of `F`, pick `f ∈ F` with `sup_{s∈S} |f(s) - s| < ε/2`.
4. For `x ∈ K`: `|f(g(x)) - h(x)| ≤ |f(g(x)) - g(x)| + |g(x) - h(x)| < ε/2 + ε/2 = ε`. -/
theorem lemma_A_6 {r : ℕ} {F : Set (ℝ → ℝ)} {G : Set ((Fin r → ℝ) → ℝ)}
    (hF : UniformDenseOnCompactaℝ F {f : ℝ → ℝ | Continuous f})
    (hG : UniformDenseOnCompacta G (continuousClass r)) :
    UniformDenseOnCompacta {h | ∃ g ∈ G, ∃ f ∈ F, h = f ∘ g}
      (continuousClass r) := by
  intro K hK h hh_cont ε hε
  have hε2_pos : 0 < ε / 2 := by linarith
  -- Step 1: Pick g ∈ G close to h on K
  rcases hG K hK h hh_cont (ε / 2) hε2_pos with ⟨g, hg_mem, hg_approx⟩
  -- hg_approx : ∀ x ∈ K, |g x - h x| < ε / 2
  have hh_cont' : Continuous h := hh_cont
  -- Step 2: h is bounded on K (continuous image of compact is compact, hence bounded)
  have h_image_compact : IsCompact (h '' K) := hK.image hh_cont'
  have h_bdd_above : BddAbove (h '' K) := h_image_compact.bddAbove
  have h_bdd_below : BddBelow (h '' K) := h_image_compact.bddBelow
  rcases h_bdd_above with ⟨M₁, hM₁⟩
  rcases h_bdd_below with ⟨M₂, hM₂⟩
  -- hM₁ : ∀ y ∈ h '' K, y ≤ M₁
  -- hM₂ : ∀ y ∈ h '' K, M₂ ≤ y
  set M := |M₁| + |M₂| + ε / 2 with hM_def
  -- For x ∈ K, we have |h x| ≤ |M₁| + |M₂|
  have h_bound (x : Fin r → ℝ) (hx : x ∈ K) : |h x| ≤ |M₁| + |M₂| := by
    have hx_image : h x ∈ h '' K := ⟨x, hx, rfl⟩
    have h_le_M₁ : h x ≤ M₁ := hM₁ hx_image
    have h_ge_M₂ : M₂ ≤ h x := hM₂ hx_image
    rw [abs_le]
    constructor
    · -- -(|M₁| + |M₂|) ≤ h x
      have hneg : -(|M₁| + |M₂|) ≤ M₂ := by
        have h_abs_nonneg : 0 ≤ |M₁| := abs_nonneg _
        have h_neg_abs : -|M₂| ≤ M₂ := neg_abs_le M₂
        linarith
      linarith
    · -- h x ≤ |M₁| + |M₂|
      have hpos : M₁ ≤ |M₁| + |M₂| := by
        have h_abs_nonneg : 0 ≤ |M₂| := abs_nonneg _
        have h_le_abs : M₁ ≤ |M₁| := le_abs_self M₁
        linarith
      linarith
  -- For x ∈ K, we have |g x| ≤ M
  have hg_bound (x : Fin r → ℝ) (hx : x ∈ K) : |g x| ≤ M := by
    have h_approx := hg_approx x hx
    -- h_approx : |g x - h x| < ε / 2
    have h_triangle : |g x| ≤ |g x - h x| + |h x| := by
      calc
        |g x| = |(g x - h x) + h x| := by rw [sub_add_cancel]
        _ ≤ |g x - h x| + |h x| := abs_add_le _ _
    have h_h_bound : |h x| ≤ |M₁| + |M₂| := h_bound x hx
    rw [hM_def]
    linarith
  -- Hence g x ∈ [-M, M] for x ∈ K
  have hg_mem_Icc (x : Fin r → ℝ) (hx : x ∈ K) : g x ∈ Set.Icc (-M) M := by
    have h := hg_bound x hx
    rw [abs_le] at h
    exact h
  -- The interval [-M, M] is compact
  have hS_compact : IsCompact (Set.Icc (-M) M) := isCompact_Icc
  -- Step 3: The identity function is continuous, so apply density of F
  have hid_mem : id ∈ {f : ℝ → ℝ | Continuous f} := continuous_id
  rcases hF (Set.Icc (-M) M) hS_compact id hid_mem (ε / 2) hε2_pos with ⟨f, hf_mem, hf_approx⟩
  -- hf_approx : ∀ s ∈ Set.Icc (-M) M, |f s - id s| < ε / 2
  -- Step 4: f ∘ g approximates h on K
  refine ⟨f ∘ g, ?_, ?_⟩
  · -- f ∘ g is in the composition class
    refine ⟨g, hg_mem, f, hf_mem, rfl⟩
  · -- approximation bound
    intro x hx
    have hgx_mem : g x ∈ Set.Icc (-M) M := hg_mem_Icc x hx
    have h_f_approx := hf_approx (g x) hgx_mem
    -- h_f_approx : |f (g x) - id (g x)| < ε / 2, i.e., |f (g x) - g x| < ε / 2
    simp only [id_eq] at h_f_approx
    have h_g_approx := hg_approx x hx
    -- h_g_approx : |g x - h x| < ε / 2
    calc
      |(f ∘ g) x - h x| = |f (g x) - h x| := rfl
      _ = |(f (g x) - g x) + (g x - h x)| := by
        rw [show f (g x) - h x = (f (g x) - g x) + (g x - h x) by ring]
      _ ≤ |f (g x) - g x| + |g x - h x| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring

end HornikApproximation
