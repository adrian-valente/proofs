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

/-! ## Closure properties of the r-dimensional Σ class -/

/-- `Σ'(Ψ)` on `ℝ^r` is closed under scalar multiplication. -/
theorem sigmaClass_smul {Ψ : ℝ → ℝ} (c : ℝ) {f : (Fin r → ℝ) → ℝ}
    (hf : f ∈ sigmaClass Ψ r) : (c • f) ∈ sigmaClass Ψ r := by
  rcases hf with ⟨N, β, w, b, rfl⟩
  refine ⟨N, fun j => c * β j, w, b, ?_⟩
  ext x
  simp [sigmaNetworkAffine, sigmaNetwork, Finset.mul_sum, smul_eq_mul, mul_assoc]

/-- `Σ'(Ψ)` on `ℝ^r` is closed under addition. -/
theorem sigmaClass_add {Ψ : ℝ → ℝ} {f g : (Fin r → ℝ) → ℝ}
    (hf : f ∈ sigmaClass Ψ r) (hg : g ∈ sigmaClass Ψ r) :
    (f + g) ∈ sigmaClass Ψ r := by
  rcases hf with ⟨N, β, w, b, rfl⟩
  rcases hg with ⟨M, γ, v, d, rfl⟩
  refine ⟨N + M, Fin.addCases β γ, Fin.addCases w v, Fin.addCases b d, ?_⟩
  ext x
  simp [sigmaNetworkAffine, sigmaNetwork, Fin.sum_univ_add, Fin.addCases, Pi.add_apply]

/-- `Σ'(Ψ)` on `ℝ^r` is closed under finite weighted sums. -/
theorem sigmaClass_sum {Ψ : ℝ → ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) (g : ι → (Fin r → ℝ) → ℝ) (hg : ∀ j, g j ∈ sigmaClass Ψ r) :
    (fun x => ∑ j, β j * g j x) ∈ sigmaClass Ψ r := by
  classical
  have h : ∀ s : Finset ι, (fun x => ∑ j ∈ s, β j * g j x) ∈ sigmaClass Ψ r := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
        ext x; simp [sigmaNetworkAffine, sigmaNetwork]
    | @insert i s hi ih =>
        have hterm : (fun x => β i * g i x) ∈ sigmaClass Ψ r := by
          have hsmul := sigmaClass_smul (β i) (hg i)
          have h_eq : (β i • g i) = (fun x => β i * g i x) := by
            ext x; simp
          rw [h_eq] at hsmul
          exact hsmul
        have hadd := sigmaClass_add hterm ih
        have h_eq2 : ((fun x => β i * g i x) + (fun x => ∑ j ∈ s, β j * g j x)) =
            (fun x => β i * g i x + ∑ j ∈ s, β j * g j x) := by
          ext x; simp
        rw [h_eq2] at hadd
        simpa [hi, Finset.sum_insert] using hadd
  simpa using h Finset.univ

/-! ## Bounding affine maps on compact sets -/

/-- For a finite family of affine maps and a compact set `K`, there exists `M > 0`
such that `|affineMap (w j) (b j) x| ≤ M` for all `j` and all `x ∈ K`. -/
lemma exists_bound_affineMaps_on_compact {r N : ℕ} (w : Fin N → Fin r → ℝ) (b : Fin N → ℝ)
    (K : Set (Fin r → ℝ)) (hK : IsCompact K) :
    ∃ M : ℝ, M > 0 ∧ ∀ j : Fin N, ∀ x ∈ K, |affineMap (w j) (b j) x| ≤ M := by
  have h_each : ∀ j : Fin N, ∃ M_j : ℝ, 0 ≤ M_j ∧ ∀ x ∈ K, |affineMap (w j) (b j) x| ≤ M_j := by
    intro j
    have h_cont : Continuous (affineMap (w j) (b j)) := continuous_affineMap _ _
    have h_image_compact : IsCompact (affineMap (w j) (b j) '' K) := hK.image h_cont
    rcases h_image_compact.bddAbove with ⟨M₁, hM₁⟩
    rcases h_image_compact.bddBelow with ⟨M₂, hM₂⟩
    set M_j := max |M₁| |M₂| with hM_j
    have hM_j_nonneg : 0 ≤ M_j := by
      rw [hM_j]
      exact le_trans (abs_nonneg _) (le_max_left _ _)
    refine ⟨M_j, hM_j_nonneg, ?_⟩
    intro x hx
    have hx_image : affineMap (w j) (b j) x ∈ affineMap (w j) (b j) '' K := ⟨x, hx, rfl⟩
    have h_le_M₁ : affineMap (w j) (b j) x ≤ M₁ := hM₁ hx_image
    have h_ge_M₂ : M₂ ≤ affineMap (w j) (b j) x := hM₂ hx_image
    rw [abs_le]
    constructor
    · have h_neg : -M_j ≤ M₂ := by
        rw [hM_j]
        have h1 : -|M₂| ≤ M₂ := neg_abs_le _
        have h2 : -max |M₁| |M₂| ≤ -|M₂| := neg_le_neg (le_max_right _ _)
        linarith
      linarith
    · have h_pos : M₁ ≤ M_j := by
        rw [hM_j]
        have h1 : M₁ ≤ |M₁| := le_abs_self _
        have h2 : |M₁| ≤ max |M₁| |M₂| := le_max_left _ _
        linarith
      linarith
  choose M hM_nonneg hM using h_each
  by_cases hN : N = 0
  · subst hN
    refine ⟨1, by norm_num, ?_⟩
    intro j
    exact Fin.elim0 j
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    haveI : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
    let Mmax := Finset.sup' Finset.univ Finset.univ_nonempty M
    have hMmax_nonneg : 0 ≤ Mmax := by
      let j0 : Fin N := ⟨0, hNpos⟩
      have hM0_nonneg : 0 ≤ M j0 := hM_nonneg j0
      exact le_trans hM0_nonneg (Finset.le_sup' M (Finset.mem_univ j0))
    refine ⟨Mmax + 1, by linarith, ?_⟩
    intro j x hx
    have h := hM j x hx
    have h_le : M j ≤ Mmax := Finset.le_sup' M (Finset.mem_univ j)
    linarith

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


/-! ## Lemma A.2: extending to arbitrary squashing functions -/

/-- Construct the threshold sequence `r_0, ..., r_Q` where `r_0 = -R`, `r_Q = R`,
and `F(r_j) = j/Q` for `0 < j < Q`.  The sequence is strictly increasing.

The construction picks each `r_j` (for `0 < j < Q`) independently using the
intermediate value theorem on `[-R, R]`, then uses monotonicity of `F` to prove
the points are strictly increasing. -/
lemma exists_threshold_sequence {F : ℝ → ℝ} (hFcont : Continuous F) (hFmono : Monotone F)
    {R : ℝ} {Q : ℕ} (hQ : 2 ≤ Q) (hRneg : F (-R) < 1/(Q:ℝ)) (hRpos : 1 - 1/(Q:ℝ) < F R) :
    ∃ (r : ℕ → ℝ),
      r 0 = -R ∧
      r Q = R ∧
      (∀ j, j < Q → r j < r (j+1)) ∧
      (∀ j, 0 < j → j < Q → F (r j) = (j : ℝ) / (Q : ℝ)) := by
  have hQpos : 0 < Q := by omega
  have hQreal_pos : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hQreal_ne : (Q : ℝ) ≠ 0 := by linarith
  have hQreal_nonneg : 0 ≤ (Q : ℝ) := by linarith
  -- R > 0 (since F(-R) < 1/Q ≤ 1/2 < 1-1/Q < F(R) and F is monotone)
  have hRpos' : R > 0 := by
    by_contra! hle
    have h_negR_ge_R : -R ≥ R := by linarith
    have hF_le : F R ≤ F (-R) := hFmono h_negR_ge_R
    have h_ineq : 1/(Q:ℝ) ≤ 1 - 1/(Q:ℝ) := by
      have hQ2 : (2:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hQ
      have h1 : 1/(Q:ℝ) ≤ 1/2 :=
        (one_div_le_one_div hQreal_pos (by norm_num)).mpr hQ2
      linarith
    linarith [hRneg, hRpos, hF_le, h_ineq]
  have h_negR_lt_R : -R < R := by linarith
  -- For each j with 0 < j < Q, pick r_j ∈ (-R, R) with F(r_j) = j/Q via IVT
  have h_exists_j : ∀ j : ℕ, 0 < j → j < Q → ∃ x ∈ Set.Ioo (-R) R, F x = (j : ℝ) / (Q : ℝ) := by
    intro j hjpos hjlt
    have h_low : F (-R) < (j : ℝ) / (Q : ℝ) := by
      have h_one_le_j : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
      have h_div : 1/(Q:ℝ) ≤ (j : ℝ)/(Q:ℝ) :=
        div_le_div_of_nonneg_right h_one_le_j hQreal_nonneg
      linarith
    have h_high : (j : ℝ) / (Q : ℝ) < F R := by
      have hj_le_Qsub1 : j ≤ Q - 1 := by omega
      have h_cast : (j : ℝ) ≤ ((Q - 1 : ℕ) : ℝ) := by exact_mod_cast hj_le_Qsub1
      have h_div : (j : ℝ)/(Q:ℝ) ≤ ((Q - 1 : ℕ) : ℝ)/(Q:ℝ) :=
        div_le_div_of_nonneg_right h_cast hQreal_nonneg
      have h_Qsub1_eq : ((Q - 1 : ℕ) : ℝ)/(Q:ℝ) = 1 - 1/(Q:ℝ) := by
        have hQ1 : 1 ≤ Q := by omega
        rw [Nat.cast_sub hQ1, Nat.cast_one]
        field_simp [hQreal_ne]
      rw [h_Qsub1_eq] at h_div
      linarith
    rcases exists_between hFcont h_negR_lt_R h_low h_high with ⟨x, ⟨hx_low, hx_high⟩, hx_eq⟩
    exact ⟨x, ⟨hx_low, hx_high⟩, hx_eq⟩
  -- Define the full sequence r : ℕ → ℝ
  set r : ℕ → ℝ := fun j =>
    if j = 0 then -R
    else if j = Q then R
    else if h : 0 < j ∧ j < Q then Classical.choose (h_exists_j j h.1 h.2)
    else 0
  with hr_def
  have hr0 : r 0 = -R := by simp [r, hr_def]
  have hrQ : r Q = R := by
    dsimp [r]
    have hQ_ne_0 : Q ≠ 0 := by omega
    simp [hQ_ne_0]
  have hr_pos : ∀ j, 0 < j → j < Q → r j ∈ Set.Ioo (-R) R ∧ F (r j) = (j : ℝ) / (Q : ℝ) := by
    intro j hjpos hjlt
    have h_def : r j = Classical.choose (h_exists_j j hjpos hjlt) := by
      dsimp [r]
      have hj_ne_0 : j ≠ 0 := by omega
      have hj_ne_Q : j ≠ Q := by omega
      simp [hj_ne_0, hj_ne_Q, hjpos, hjlt]
    rw [h_def]
    exact Classical.choose_spec (h_exists_j j hjpos hjlt)
  have hrF : ∀ j, 0 < j → j < Q → F (r j) = (j : ℝ) / (Q : ℝ) := by
    intro j hjpos hjlt; exact (hr_pos j hjpos hjlt).2
  have hr_mem_Ioo : ∀ j, 0 < j → j < Q → r j ∈ Set.Ioo (-R) R := by
    intro j hjpos hjlt; exact (hr_pos j hjpos hjlt).1
  -- Now prove strict monotonicity: r j < r (j+1) for j < Q
  have hrlt : ∀ j, j < Q → r j < r (j+1) := by
    intro j hj
    by_cases hj0 : j = 0
    · -- j = 0: r 0 = -R, r 1 ∈ (-R, R) (since Q ≥ 2, we have 1 < Q)
      subst hj0
      have h1_lt_Q : 1 < Q := by omega
      have h_mem := hr_mem_Ioo 1 (by omega) h1_lt_Q
      rcases h_mem with ⟨h_low, h_high⟩
      rw [hr0]
      exact h_low
    · -- j > 0
      have hjpos : 0 < j := by omega
      by_cases hj1_eq_Q : j+1 = Q
      · -- j+1 = Q, so r(j+1) = R, and r j ∈ (-R, R)
        have h_mem := hr_mem_Ioo j hjpos hj
        rcases h_mem with ⟨h_low, h_high⟩
        rw [hj1_eq_Q, hrQ]
        exact h_high
      · -- j+1 < Q, both r j and r(j+1) are from the IVT construction
        have hj1_lt_Q : j+1 < Q := by omega
        have hj1pos : 0 < j+1 := by omega
        have hFj : F (r j) = (j : ℝ) / (Q : ℝ) := hrF j hjpos hj
        have hFj1 : F (r (j+1)) = ((j+1 : ℕ) : ℝ) / (Q : ℝ) := hrF (j+1) hj1pos hj1_lt_Q
        -- Since F is monotone and F(r j) < F(r (j+1)), we have r j < r (j+1)
        by_contra! hle
        -- hle : r (j+1) ≤ r j
        have hF_le : F (r (j+1)) ≤ F (r j) := hFmono hle
        rw [hFj, hFj1] at hF_le
        -- Now (j+1)/Q ≤ j/Q, which is false since Q > 0
        have h_lt : (j : ℝ) / (Q : ℝ) < ((j+1 : ℕ) : ℝ) / (Q : ℝ) := by
          refine div_lt_div_of_pos_right ?_ hQreal_pos
          push_cast
          nlinarith
        linarith
  exact ⟨r, hr0, hrQ, hrlt, hrF⟩

/-- Given a strictly increasing sequence `r_0 < r_1 < ... < r_Q` and `x` with
`r 0 ≤ x < r Q`, there exists `k < Q` such that `r k ≤ x < r (k+1)`. -/
lemma exists_interval {r : ℕ → ℝ} {Q : ℕ} {x : ℝ}
    (hx0 : r 0 ≤ x) (hxQ : x < r Q) : ∃ k : Fin Q, r k ≤ x ∧ x < r (k+1) := by
  -- Let S be the set of indices j ≤ Q such that r j ≤ x
  let S : Finset ℕ := (Finset.range (Q+1)).filter (fun j => r j ≤ x)
  have hS_nonempty : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx0⟩⟩
  let k := S.max' hS_nonempty
  have hk_mem : k ∈ S := Finset.max'_mem _ hS_nonempty
  have hk_range : k < Q + 1 := by
    have := (Finset.mem_filter.mp hk_mem).1
    rw [Finset.mem_range] at this
    exact this
  have hk_le_x : r k ≤ x := (Finset.mem_filter.mp hk_mem).2
  by_cases hkQ : k < Q
  · -- k < Q, so k+1 ≤ Q. Since k is maximal in S, k+1 ∉ S, so r(k+1) > x
    have hk1_notin_S : k+1 ∉ S := by
      intro hmem
      have hle := Finset.le_max' S (k+1) hmem
      omega
    have hk1_range : k+1 < Q+1 := by omega
    have h_not_le : ¬ r (k+1) ≤ x := by
      intro hle
      apply hk1_notin_S
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_range, hle⟩
    have hx_lt : x < r (k+1) := by linarith
    exact ⟨⟨k, hkQ⟩, hk_le_x, hx_lt⟩
  · -- k ≥ Q, but k < Q+1, so k = Q. Then r Q ≤ x, contradicting hxQ
    have hk_eq_Q : k = Q := by omega
    rw [hk_eq_Q] at hk_le_x
    linarith

/-- If `r` is strictly increasing up to `Q`, then `r` is monotone on `{0,...,Q}`. -/
lemma monotone_of_strictMono {r : ℕ → ℝ} {Q : ℕ} (hrlt : ∀ j, j < Q → r j < r (j+1)) :
    ∀ j k, j ≤ k → k ≤ Q → r j ≤ r k := by
  intro j k hjk hkQ
  rcases Nat.exists_eq_add_of_le hjk with ⟨d, hd⟩
  subst hd
  revert hkQ
  induction d with
  | zero =>
      intro; rfl
  | succ d ih =>
      intro hkQ
      -- hkQ : j + (d + 1) ≤ Q
      rw [Nat.add_succ]
      have h_lt : r (j + d) < r ((j + d) + 1) := hrlt (j + d) (by omega)
      have h_le : r j ≤ r (j + d) := by
        apply ih
        · omega
        · omega
      linarith

/-- **Lemma A.2** (Hornik, Stinchcombe & White 1989).

Let `F` be a continuous squashing function and `Ψ` an arbitrary squashing function.
For every `ε > 0` there exists `H ∈ Σ'(Ψ)` (one-dimensional) such that
`sup_{t∈ℝ} |F(t) - H(t)| < ε`. -/
theorem lemma_A_2 {F Ψ : ℝ → ℝ} (hF : IsSquashing F) (hFcont : Continuous F) (hΨ : IsSquashing Ψ)
    {ε : ℝ} (hε : ε > 0) :
    ∃ H ∈ sigmaClassℝ Ψ, (∀ x : ℝ, |F x - H x| < ε) ∧ (∀ x : ℝ, 0 ≤ H x ∧ H x ≤ 1) := by
  -- Step 1: Pick Q ≥ 2 with 1/Q < ε/2
  have h_exists_Q : ∃ Q : ℕ, 2 ≤ Q ∧ 1/(Q:ℝ) < ε/2 := by
    have h_arch : ∃ Q : ℕ, (max (2 : ℝ) (2/ε) : ℝ) < (Q : ℝ) :=
      exists_nat_gt _
    rcases h_arch with ⟨Q, hQ⟩
    have hQ2 : 2 ≤ Q := by
      by_contra! h
      have hQ_lt_2 : (Q : ℝ) < 2 := by exact_mod_cast (by omega : Q < 2)
      have h_max_le : (2 : ℝ) ≤ max (2 : ℝ) (2/ε) := le_max_left _ _
      linarith
    have hQε : 1/(Q:ℝ) < ε/2 := by
      have hQpos : 0 < Q := by omega
      have hQreal_pos : (0 : ℝ) < Q := by exact_mod_cast hQpos
      have h_max_le : 2/ε ≤ max (2 : ℝ) (2/ε) := le_max_right _ _
      have h_2divε_lt_Q : 2/ε < (Q : ℝ) := by linarith
      have h_mul : 2 < (Q : ℝ) * ε := (div_lt_iff₀ hε).mp h_2divε_lt_Q
      have h_div : 2/(Q:ℝ) < ε := (div_lt_iff₀ hQreal_pos).mpr (by
        rw [mul_comm]; exact h_mul)
      calc
        1/(Q:ℝ) = (2/(Q:ℝ)) * (1/2) := by ring
        _ < ε * (1/2) := mul_lt_mul_of_pos_right h_div (by norm_num)
        _ = ε/2 := by ring
    exact ⟨Q, hQ2, hQε⟩
  rcases h_exists_Q with ⟨Q, hQ, hQε⟩
  have hQpos : 0 < Q := by omega
  have hQreal_pos : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hQreal_ne : (Q : ℝ) ≠ 0 := by linarith
  haveI : Nonempty (Fin Q) := ⟨⟨0, by omega⟩⟩
  -- Step 2: Pick R > 0 with F(-R) < 1/Q and F(R) > 1-1/Q
  have h_one_div_Q_pos : 0 < 1/(Q:ℝ) := div_pos (by norm_num) hQreal_pos
  rcases hF.exists_threshold h_one_div_Q_pos with ⟨R, hRpos, hRneg, hRpos'⟩
  -- hRneg : F (-R) < 1/Q, hRpos' : 1 - 1/Q < F R
  -- Step 3: Construct the threshold sequence
  rcases exists_threshold_sequence hFcont hF.monotone hQ hRneg hRpos' with ⟨r, hr0, hrQ, hrlt, hrF⟩
  have hr_mono : ∀ j k, j ≤ k → k ≤ Q → r j ≤ r k :=
    monotone_of_strictMono hrlt
  -- Step 4: Pick M > 0 with Ψ(-M) < ε/(2Q) and Ψ(M) > 1-ε/(2Q)
  have h_eps_div_pos : 0 < ε/(2*(Q:ℝ)) := by
    refine div_pos hε (by nlinarith)
  rcases hΨ.exists_threshold h_eps_div_pos with ⟨M, hMpos, hMneg, hMpos'⟩
  -- hMneg : Ψ (-M) < ε/(2Q), hMpos' : 1 - ε/(2Q) < Ψ M
  -- Step 5: For each j : Fin Q, construct affine map A_j with A_j(r_j) = -M, A_j(r_{j+1}) = M
  have h_affine : ∀ j : Fin Q, ∃ a b : ℝ, a > 0 ∧
      affineMapℝ a b (r j) = -M ∧ affineMapℝ a b (r (j+1)) = M := by
    intro j
    have h_lt : r j < r (j+1) := hrlt j j.2
    exact exists_affineMapℝ_inc h_lt hMpos
  choose a b ha_pos ha_neg ha_pos' using h_affine
  -- Step 6: Define H(x) = Σ_{j:Fin Q} (1/Q) * Ψ(a_j * x + b_j)
  set β := fun _ : Fin Q => 1/(Q:ℝ) with hβ_def
  set H := sigmaNetworkℝ Ψ β a b with hH_def
  have hH_mem : H ∈ sigmaClassℝ Ψ := sigmaNetworkℝ_mem_sigmaClassℝ Ψ β a b
  have hβ_pos : ∀ j, 0 < β j := by
    intro j; dsimp [β]; exact div_pos (by norm_num) hQreal_pos
  have hβ_nonneg : ∀ j, 0 ≤ β j := fun j => (hβ_pos j).le
  have h_sum_β : ∑ j : Fin Q, β j = 1 := by
    simp [β, hβ_def, Finset.sum_const, smul_eq_mul, hQreal_ne]
  have hH_bounds : ∀ x : ℝ, 0 ≤ H x ∧ H x ≤ 1 := by
    intro x
    have hH_nonneg : 0 ≤ H x := by
      rw [hH_def, sigmaNetworkℝ_apply]
      refine Finset.sum_nonneg (fun j _ => mul_nonneg (hβ_nonneg j) (hΨ.zero_le _))
    have hH_le_one : H x ≤ 1 := by
      rw [hH_def, sigmaNetworkℝ_apply]
      calc
        ∑ j : Fin Q, β j * Ψ (a j * x + b j) ≤ ∑ j : Fin Q, β j * 1 :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hΨ.le_one _) (hβ_nonneg j))
        _ = ∑ j : Fin Q, β j := by simp
        _ = 1 := h_sum_β
    exact ⟨hH_nonneg, hH_le_one⟩
  refine ⟨H, hH_mem, ?_, hH_bounds⟩
  -- Step 7: Error analysis for any x : ℝ
  intro x
  have hH_nonneg : 0 ≤ H x := (hH_bounds x).1
  have hH_le_one : H x ≤ 1 := (hH_bounds x).2
  -- Helper: A_j is strictly increasing (since a_j > 0)
  have hA_strictMono : ∀ j, StrictMono (affineMapℝ (a j) (b j)) := by
    intro j u v huv
    dsimp [affineMapℝ]
    nlinarith [ha_pos j]
  -- We have three cases: x ≤ r 0, x ≥ r Q, or r 0 < x < r Q
  by_cases hx_le_r0 : x ≤ r 0
  · -- Case 1: x ≤ r 0 = -R
    have hFx_le : F x ≤ F (r 0) := hF.monotone hx_le_r0
    rw [hr0] at hFx_le
    have hFx_lt : F x < ε/2 := by linarith [hFx_le, hRneg, hQε]
    have hFx_nonneg : 0 ≤ F x := hF.zero_le x
    -- For each j, A_j(x) ≤ A_j(r 0) ≤ A_j(r j) = -M, so Ψ(A_j(x)) < ε/(2Q)
    have hH_lt : H x < ε/2 := by
      rw [hH_def, sigmaNetworkℝ_apply]
      have h_each_lt : ∀ j : Fin Q, β j * Ψ (a j * x + b j) < β j * (ε/(2*(Q:ℝ))) := by
        intro j
        have hA_le : a j * x + b j ≤ -M := by
          have hx_le_rj : x ≤ r j := by
            have h_r0_le_rj : r 0 ≤ r j := hr_mono 0 j (by omega) (Nat.le_of_lt j.2)
            linarith
          have hA_le' : affineMapℝ (a j) (b j) x ≤ affineMapℝ (a j) (b j) (r j) :=
            hA_strictMono j |>.monotone hx_le_rj
          rw [ha_neg j] at hA_le'
          simpa [affineMapℝ] using hA_le'
        have hΨ_lt : Ψ (a j * x + b j) < ε/(2*(Q:ℝ)) := by
          have hΨ_le : Ψ (a j * x + b j) ≤ Ψ (-M) := hΨ.monotone hA_le
          linarith
        exact mul_lt_mul_of_pos_left hΨ_lt (hβ_pos j)
      calc
        ∑ j : Fin Q, β j * Ψ (a j * x + b j) < ∑ j : Fin Q, β j * (ε/(2*(Q:ℝ))) :=
          Finset.sum_lt_sum (fun j _ => (h_each_lt j).le) (by
            have h_nonempty : (Finset.univ : Finset (Fin Q)).Nonempty :=
              Finset.univ_nonempty
            rcases h_nonempty with ⟨j, hj⟩
            exact ⟨j, hj, h_each_lt j⟩)
        _ = (∑ j : Fin Q, β j) * (ε/(2*(Q:ℝ))) := by simp [Finset.sum_mul]
        _ = 1 * (ε/(2*(Q:ℝ))) := by rw [h_sum_β]
        _ = ε/(2*(Q:ℝ)) := by ring
        _ ≤ ε/2 := by
          have h : ε/(2*(Q:ℝ)) = (ε/2) * (1/(Q:ℝ)) := by ring
          rw [h]
          have h_nonpos : 1/(Q:ℝ) ≤ 1 := (div_le_one hQreal_pos).mpr (by exact_mod_cast hQpos)
          have h_nonneg : 0 ≤ ε/2 := by linarith
          calc
            (ε/2) * (1/(Q:ℝ)) ≤ (ε/2) * 1 := mul_le_mul_of_nonneg_left h_nonpos h_nonneg
            _ = ε/2 := by ring
    -- Combine: 0 ≤ F x < ε/2 and 0 ≤ H x < ε/2, so |F x - H x| < ε
    rw [abs_lt]
    constructor
    · linarith
    · linarith
  · -- x > r 0
    by_cases hx_ge_rQ : x ≥ r Q
    · -- Case 2: x ≥ r Q = R
      have hFx_ge : F x ≥ F (r Q) := hF.monotone hx_ge_rQ
      rw [hrQ] at hFx_ge
      have hFx_gt : 1 - ε/2 < F x := by
        have h1 : 1 - ε/2 < 1 - 1/(Q:ℝ) := by linarith
        have h2 : 1 - 1/(Q:ℝ) < F R := hRpos'
        have h3 : F R ≤ F x := hFx_ge
        linarith
      have hFx_le_one : F x ≤ 1 := hF.le_one x
      -- For each j, A_j(x) ≥ A_j(r Q) ≥ A_j(r (j+1)) = M, so Ψ(A_j(x)) > 1 - ε/(2Q)
      have hH_gt : 1 - ε/2 < H x := by
        rw [hH_def, sigmaNetworkℝ_apply]
        have h_each_gt : ∀ j : Fin Q, β j * (1 - ε/(2*(Q:ℝ))) < β j * Ψ (a j * x + b j) := by
          intro j
          have hA_ge : M ≤ a j * x + b j := by
            have hrj1_le_x : r (j+1) ≤ x := by
              have h_rj1_le_rQ : r (j+1) ≤ r Q := hr_mono (j+1) Q (by omega) (le_refl Q)
              linarith
            have hA_ge' : affineMapℝ (a j) (b j) (r (j+1)) ≤ affineMapℝ (a j) (b j) x :=
              hA_strictMono j |>.monotone hrj1_le_x
            rw [ha_pos' j] at hA_ge'
            simpa [affineMapℝ] using hA_ge'
          have hΨ_gt : 1 - ε/(2*(Q:ℝ)) < Ψ (a j * x + b j) := by
            have hΨ_ge : Ψ M ≤ Ψ (a j * x + b j) := hΨ.monotone hA_ge
            linarith
          exact mul_lt_mul_of_pos_left hΨ_gt (hβ_pos j)
        have h_sum_lower : (∑ j : Fin Q, β j * (1 - ε/(2*(Q:ℝ)))) <
            ∑ j : Fin Q, β j * Ψ (a j * x + b j) :=
          Finset.sum_lt_sum (fun j _ => (h_each_gt j).le) (by
            have h_nonempty : (Finset.univ : Finset (Fin Q)).Nonempty :=
              Finset.univ_nonempty
            rcases h_nonempty with ⟨j, hj⟩
            exact ⟨j, hj, h_each_gt j⟩)
        have h_sum_lower_eq : (∑ j : Fin Q, β j * (1 - ε/(2*(Q:ℝ)))) = 1 - ε/(2*(Q:ℝ)) := by
          calc
            (∑ j : Fin Q, β j * (1 - ε/(2*(Q:ℝ)))) = (∑ j : Fin Q, β j) * (1 - ε/(2*(Q:ℝ))) := by
              simp [Finset.sum_mul]
            _ = 1 * (1 - ε/(2*(Q:ℝ))) := by rw [h_sum_β]
            _ = 1 - ε/(2*(Q:ℝ)) := by ring
        -- Now: 1 - ε/2 < 1 - ε/(2Q) ≤ Σ β_j*(1-ε/(2Q)) < Σ β_j*Ψ(A_j(x)) = H x
        -- Wait, 1 - ε/2 ≤ 1 - ε/(2Q) since Q ≥ 1, so ε/(2Q) ≤ ε/2
        have h_eps_le : ε/(2*(Q:ℝ)) ≤ ε/2 := by
          have h : ε/(2*(Q:ℝ)) = (ε/2) * (1/(Q:ℝ)) := by ring
          rw [h]
          have h_nonpos : 1/(Q:ℝ) ≤ 1 := (div_le_one hQreal_pos).mpr (by exact_mod_cast hQpos)
          have h_nonneg : 0 ≤ ε/2 := by linarith
          calc
            (ε/2) * (1/(Q:ℝ)) ≤ (ε/2) * 1 := mul_le_mul_of_nonneg_left h_nonpos h_nonneg
            _ = ε/2 := by ring
        have h_mid : 1 - ε/2 ≤ 1 - ε/(2*(Q:ℝ)) := by linarith
        have h_eq' : 1 - ε/(2*(Q:ℝ)) = (∑ j : Fin Q, β j * (1 - ε/(2*(Q:ℝ)))) := by
          rw [h_sum_lower_eq]
        have h_lt' : (∑ j : Fin Q, β j * (1 - ε/(2*(Q:ℝ)))) <
            (∑ j : Fin Q, β j * Ψ (a j * x + b j)) := h_sum_lower
        linarith
      -- Combine: 1-ε/2 < F x ≤ 1 and 1-ε/2 < H x ≤ 1, so |F x - H x| < ε
      rw [abs_lt]
      constructor
      · linarith
      · linarith
    · -- Case 3: r 0 < x < r Q
      have hx_gt_r0 : r 0 < x := by linarith
      have hx_lt_rQ : x < r Q := by linarith
      rcases exists_interval (by linarith) hx_lt_rQ with ⟨k, hk_le_x, hx_lt_k1⟩
      set kval := k.val with hkval_def
      have hkval_lt_Q : kval < Q := k.2
      have hkval_le_Q : kval ≤ Q := Nat.le_of_lt hkval_lt_Q
      have hFx_lower : F (r kval) ≤ F x := hF.monotone hk_le_x
      have hFx_upper : F x ≤ F (r (kval+1)) := hF.monotone (by linarith)
      -- Helper: for j < kval, A_j(x) ≥ M; for j > kval, A_j(x) ≤ -M
      have hA_ge_M : ∀ j : Fin Q, j.val < kval → M ≤ a j * x + b j := by
        intro j hj
        have h_le : j.val + 1 ≤ kval := by omega
        have h_r_le : r (j.val + 1) ≤ r kval :=
          hr_mono (j.val + 1) kval h_le hkval_le_Q
        have hrj1_le_x : r (j.val + 1) ≤ x := by linarith
        have hA_ge' : affineMapℝ (a j) (b j) (r (j.val + 1)) ≤ affineMapℝ (a j) (b j) x :=
          StrictMono.monotone (hA_strictMono j) hrj1_le_x
        have ha_pos'_j : affineMapℝ (a j) (b j) (r (j.val + 1)) = M := by
          simpa using ha_pos' j
        rw [ha_pos'_j] at hA_ge'
        simpa [affineMapℝ] using hA_ge'
      have hA_le_negM : ∀ j : Fin Q, kval < j.val → a j * x + b j ≤ -M := by
        intro j hj
        have h_le : kval + 1 ≤ j.val := by omega
        have h_r_le : r (kval + 1) ≤ r j.val :=
          hr_mono (kval + 1) j.val h_le (Nat.le_of_lt j.2)
        have hx_le_rj : x ≤ r j.val := by linarith
        have hA_le' : affineMapℝ (a j) (b j) x ≤ affineMapℝ (a j) (b j) (r j.val) :=
          StrictMono.monotone (hA_strictMono j) hx_le_rj
        have ha_neg_j : affineMapℝ (a j) (b j) (r j.val) = -M := by
          simpa using ha_neg j
        rw [ha_neg_j] at hA_le'
        simpa [affineMapℝ] using hA_le'
      -- Sum lemma: Σ_{j.val < m} β_j = m/Q for m < Q
      have h_sum_β_lt : ∀ m : ℕ, m < Q →
          (∑ j ∈ (Finset.univ : Finset (Fin Q)).filter (fun j => j.val < m), β j) = (m : ℝ)/(Q:ℝ) := by
        intro m hm
        have h_card : ((Finset.univ : Finset (Fin Q)).filter (fun j => j.val < m)).card = m := by
          have h_eq : (Finset.univ.filter (fun j => j.val < m)) = Finset.Iio (⟨m, hm⟩ : Fin Q) := by
            ext j; simp [Fin.lt_def]
          rw [h_eq, Fin.card_Iio]
        calc
          (∑ j ∈ (Finset.univ : Finset (Fin Q)).filter (fun j => j.val < m), β j) = 
              (∑ j ∈ (Finset.univ : Finset (Fin Q)).filter (fun j => j.val < m), (1/(Q:ℝ))) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            simp [β, hβ_def]
          _ = ((Finset.univ : Finset (Fin Q)).filter (fun j => j.val < m)).card • (1/(Q:ℝ)) := by
            rw [Finset.sum_const]
          _ = m • (1/(Q:ℝ)) := by rw [h_card]
          _ = (m : ℝ) * (1/(Q:ℝ)) := by simp
          _ = (m : ℝ)/(Q:ℝ) := by ring
      -- Sum lemma: Σ_{j.val ≤ m} β_j = (m+1)/Q for m < Q
      have h_sum_β_le : ∀ m : ℕ, m < Q →
          (∑ j ∈ (Finset.univ : Finset (Fin Q)).filter (fun j => j.val ≤ m), β j) = ((m+1 : ℕ) : ℝ)/(Q:ℝ) := by
        intro m hm
        have h_eq_filter : ((Finset.univ : Finset (Fin Q)).filter (fun j => j.val ≤ m)) =
            ((Finset.univ : Finset (Fin Q)).filter (fun j => j.val < m + 1)) := by
          refine Finset.filter_congr (fun j _ => ?_)
          simp
        rw [h_eq_filter]
        by_cases hm1 : m + 1 < Q
        · rw [h_sum_β_lt (m+1) hm1]
          
        · have hm1_eq_Q : m + 1 = Q := by omega
          have h_all : ((Finset.univ : Finset (Fin Q)).filter (fun j => j.val < m + 1)) = Finset.univ := by
            rw [hm1_eq_Q]
            simp
          rw [h_all, h_sum_β, hm1_eq_Q]
          push_cast
          field_simp [hQreal_ne]
      -- Bound F(x) between kval/Q and (kval+1)/Q
      have hFx_low_bound : (kval : ℝ)/(Q:ℝ) ≤ F x := by
        by_cases hkval0 : kval = 0
        · rw [hkval0]; simp; exact hF.zero_le x
        · have hkpos : 0 < kval := by omega
          have hFrk : F (r kval) = (kval : ℝ)/(Q:ℝ) := hrF kval hkpos hkval_lt_Q
          rw [← hFrk]; exact hFx_lower
      have hFx_high_bound : F x ≤ ((kval+1 : ℕ) : ℝ)/(Q:ℝ) := by
        by_cases hkval1_eq_Q : kval + 1 = Q
        · rw [hkval1_eq_Q]
          push_cast
          have h_one : ((Q : ℕ) : ℝ)/(Q:ℝ) = 1 := by field_simp [hQreal_ne]
          rw [h_one]
          exact hF.le_one x
        · have hkval1_lt_Q : kval + 1 < Q := by omega
          have hkval1_pos : 0 < kval + 1 := by omega
          have hFrk1 : F (r (kval+1)) = ((kval+1 : ℕ) : ℝ)/(Q:ℝ) := hrF (kval+1) hkval1_pos hkval1_lt_Q
          rw [← hFrk1]; exact hFx_upper
      -- Common nonnegativity fact
      have h_terms_nonneg : ∀ j, 0 ≤ β j * Ψ (a j * x + b j) := by
        intro j; exact mul_nonneg (hβ_nonneg j) (hΨ.zero_le _)
      -- Lower bound for H(x): H(x) ≥ kval/Q - ε/2
      have hH_low_bound : (kval : ℝ)/(Q:ℝ) - ε/2 ≤ H x := by
        rw [hH_def, sigmaNetworkℝ_apply]
        let s := (Finset.univ : Finset (Fin Q)).filter (fun j => j.val < kval)
        have h_split := Finset.sum_add_sum_compl s (fun j => β j * Ψ (a j * x + b j))
        have h_nonneg_compl : 0 ≤ ∑ j ∈ sᶜ, β j * Ψ (a j * x + b j) :=
          Finset.sum_nonneg (fun j _ => h_terms_nonneg j)
        have h_total_ge_s : (∑ j ∈ s, β j * Ψ (a j * x + b j)) ≤ ∑ j : Fin Q, β j * Ψ (a j * x + b j) := by
          linarith
        have h_s_lower : ((kval : ℝ)/(Q:ℝ)) * (1 - ε/(2*(Q:ℝ))) ≤ ∑ j ∈ s, β j * Ψ (a j * x + b j) := by
          calc
            ((kval : ℝ)/(Q:ℝ)) * (1 - ε/(2*(Q:ℝ))) = (∑ j ∈ s, β j) * (1 - ε/(2*(Q:ℝ))) := by
              rw [h_sum_β_lt kval hkval_lt_Q]
            _ = ∑ j ∈ s, β j * (1 - ε/(2*(Q:ℝ))) := by rw [Finset.sum_mul]
            _ ≤ ∑ j ∈ s, β j * Ψ (a j * x + b j) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              rw [Finset.mem_filter] at hj
              have hA_ge : M ≤ a j * x + b j := hA_ge_M j hj.2
              have hΨ_gt : 1 - ε/(2*(Q:ℝ)) < Ψ (a j * x + b j) := by
                have hΨ_ge : Ψ M ≤ Ψ (a j * x + b j) := hΨ.monotone hA_ge
                linarith
              refine mul_le_mul_of_nonneg_left (by linarith) (hβ_nonneg j)
        have h_ineq : (kval : ℝ)/(Q:ℝ) - ε/2 ≤ ((kval : ℝ)/(Q:ℝ)) * (1 - ε/(2*(Q:ℝ))) := by
          have h_le_one : (kval : ℝ)/(Q:ℝ) ≤ 1 :=
            (div_le_one hQreal_pos).mpr (by exact_mod_cast hkval_le_Q)
          have h_mul : ((kval : ℝ)/(Q:ℝ)) * (ε/(2*(Q:ℝ))) ≤ ε/2 := by
            have h1 : ((kval : ℝ)/(Q:ℝ)) * (ε/(2*(Q:ℝ))) ≤ 1 * (ε/(2*(Q:ℝ))) :=
              mul_le_mul_of_nonneg_right h_le_one (by positivity)
            have h2 : 1 * (ε/(2*(Q:ℝ))) = ε/(2*(Q:ℝ)) := by ring
            rw [h2] at h1
            have h3 : ε/(2*(Q:ℝ)) ≤ ε/2 := by
              have h : ε/(2*(Q:ℝ)) = (ε/2) * (1/(Q:ℝ)) := by ring
              rw [h]
              have h_nonpos : 1/(Q:ℝ) ≤ 1 := (div_le_one hQreal_pos).mpr (by exact_mod_cast hQpos)
              have h_nonneg : 0 ≤ ε/2 := by linarith
              calc
                (ε/2) * (1/(Q:ℝ)) ≤ (ε/2) * 1 := mul_le_mul_of_nonneg_left h_nonpos h_nonneg
                _ = ε/2 := by ring
            linarith
          have h_rhs : ((kval : ℝ)/(Q:ℝ)) * (1 - ε/(2*(Q:ℝ))) = (kval : ℝ)/(Q:ℝ) - ((kval : ℝ)/(Q:ℝ)) * (ε/(2*(Q:ℝ))) := by
            ring
          rw [h_rhs]
          exact sub_le_sub_left h_mul ((kval : ℝ)/(Q:ℝ))
        exact le_trans h_ineq (le_trans h_s_lower h_total_ge_s)
      -- Upper bound for H(x): H(x) ≤ (kval+1)/Q + ε/2
      have hH_high_bound : H x ≤ ((kval+1 : ℕ) : ℝ)/(Q:ℝ) + ε/2 := by
        rw [hH_def, sigmaNetworkℝ_apply]
        let s := (Finset.univ : Finset (Fin Q)).filter (fun j => j.val ≤ kval)
        have h_split := Finset.sum_add_sum_compl s (fun j => β j * Ψ (a j * x + b j))
        -- Bound sum over s: each term ≤ β_j
        have h_s_upper : (∑ j ∈ s, β j * Ψ (a j * x + b j)) ≤ ∑ j ∈ s, β j := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          simpa [mul_one] using mul_le_mul_of_nonneg_left (hΨ.le_one _) (hβ_nonneg j)
        -- Bound sum over sᶜ: each term ≤ β_j * ε/(2Q)
        have h_compl_upper : (∑ j ∈ sᶜ, β j * Ψ (a j * x + b j)) ≤ (∑ j ∈ sᶜ, β j) * (ε/(2*(Q:ℝ))) := by
          calc
            (∑ j ∈ sᶜ, β j * Ψ (a j * x + b j)) ≤ (∑ j ∈ sᶜ, β j * (ε/(2*(Q:ℝ)))) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hj_not_s : j ∉ s := by rwa [Finset.mem_compl] at hj
              rw [Finset.mem_filter] at hj_not_s
              -- hj_not_s : ¬ (j ∈ univ ∧ j.val ≤ kval)
              have huniv : j ∈ (Finset.univ : Finset (Fin Q)) := Finset.mem_univ j
              simp [huniv] at hj_not_s
              have hkval_lt_j : kval < j.val := by omega
              have hA_le : a j * x + b j ≤ -M := hA_le_negM j hkval_lt_j
              have hΨ_lt : Ψ (a j * x + b j) < ε/(2*(Q:ℝ)) := by
                have hΨ_le : Ψ (a j * x + b j) ≤ Ψ (-M) := hΨ.monotone hA_le
                linarith
              refine mul_le_mul_of_nonneg_left (by linarith) (hβ_nonneg j)
            _ = (∑ j ∈ sᶜ, β j) * (ε/(2*(Q:ℝ))) := by rw [Finset.sum_mul]
        have h_sum_s_β : (∑ j ∈ s, β j) = ((kval+1 : ℕ) : ℝ)/(Q:ℝ) :=
          h_sum_β_le kval hkval_lt_Q
        have h_sum_compl_β_le_one : (∑ j ∈ sᶜ, β j) ≤ 1 := by
          have h_total := Finset.sum_add_sum_compl s β
          rw [h_sum_β] at h_total
          have h_nonneg_s : 0 ≤ ∑ j ∈ s, β j := Finset.sum_nonneg (fun j _ => hβ_nonneg j)
          linarith
        have h_eps_div_le : ε/(2*(Q:ℝ)) ≤ ε/2 := by
          have h : ε/(2*(Q:ℝ)) = (ε/2) * (1/(Q:ℝ)) := by ring
          rw [h]
          have h_nonpos : 1/(Q:ℝ) ≤ 1 := (div_le_one hQreal_pos).mpr (by exact_mod_cast hQpos)
          have h_nonneg : 0 ≤ ε/2 := by linarith
          calc
            (ε/2) * (1/(Q:ℝ)) ≤ (ε/2) * 1 := mul_le_mul_of_nonneg_left h_nonpos h_nonneg
            _ = ε/2 := by ring
        -- Combine all bounds
        have h_total : (∑ j : Fin Q, β j * Ψ (a j * x + b j)) ≤ ((kval+1 : ℕ) : ℝ)/(Q:ℝ) + ε/2 := by
          -- From h_split: total = sum_s + sum_compl
          rw [← h_split]
          -- sum_s ≤ sum_s_β = (kval+1)/Q
          -- sum_compl ≤ sum_compl_β * ε/(2Q) ≤ 1 * ε/(2Q) ≤ ε/2
          have h1 : (∑ j ∈ s, β j * Ψ (a j * x + b j)) ≤ ((kval+1 : ℕ) : ℝ)/(Q:ℝ) := by
            linarith
          have h2 : (∑ j ∈ sᶜ, β j * Ψ (a j * x + b j)) ≤ ε/2 := by
            -- from h_compl_upper and h_sum_compl_β_le_one and h_eps_div_le
            have h_temp := h_compl_upper
            -- h_temp: sum_compl ≤ (sum_compl_β) * ε/(2Q)
            -- and sum_compl_β ≤ 1, ε/(2Q) ≤ ε/2
            have h_mul : (∑ j ∈ sᶜ, β j) * (ε/(2*(Q:ℝ))) ≤ 1 * (ε/(2*(Q:ℝ))) :=
              mul_le_mul_of_nonneg_right h_sum_compl_β_le_one (by positivity)
            have h_one_mul : 1 * (ε/(2*(Q:ℝ))) = ε/(2*(Q:ℝ)) := by ring
            rw [h_one_mul] at h_mul
            linarith
          linarith
        exact h_total
      -- Combine bounds to get |F x - H x| < ε
      -- Combine bounds to get |F x - H x| < ε
      rw [abs_lt]
      constructor
      · -- -ε < F x - H x
        have h_lower : -((1/(Q:ℝ)) + ε/2) ≤ F x - H x := by
          have h := sub_le_sub hFx_low_bound hH_high_bound
          have h_eq : (kval : ℝ)/(Q:ℝ) - (((kval+1 : ℕ) : ℝ)/(Q:ℝ) + ε/2) = -((1/(Q:ℝ)) + ε/2) := by
            push_cast; ring
          rw [h_eq] at h
          exact h
        have h_lt : -ε < -((1/(Q:ℝ)) + ε/2) := by
          have hpos : 1/(Q:ℝ) + ε/2 < ε := by linarith [hQε]
          linarith
        exact lt_of_lt_of_le h_lt h_lower
      · -- F x - H x < ε
        have h_upper : F x - H x ≤ 1/(Q:ℝ) + ε/2 := by
          have h := sub_le_sub hFx_high_bound hH_low_bound
          have h_eq : ((kval+1 : ℕ) : ℝ)/(Q:ℝ) - ((kval : ℝ)/(Q:ℝ) - ε/2) = 1/(Q:ℝ) + ε/2 := by
            push_cast; ring
          rw [h_eq] at h
          exact h
        have h_lt : 1/(Q:ℝ) + ε/2 < ε := by linarith [hQε]
        exact lt_of_le_of_lt h_upper h_lt

/-! ## Product approximation lemma -/

/-- If each factor is bounded by 1 in absolute value, so is their product. -/
lemma abs_prod_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (h : ∀ k ∈ s, |a k| ≤ 1) : |∏ k ∈ s, a k| ≤ 1 := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his]
    rw [abs_mul]
    have hi : |a i| ≤ 1 := h i (Finset.mem_insert_self i s)
    have hs : |∏ k ∈ s, a k| ≤ 1 :=
      ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    have h_nonneg_abs : 0 ≤ |a i| := abs_nonneg _
    have h_nonneg_prod : 0 ≤ |∏ k ∈ s, a k| := abs_nonneg _
    nlinarith

/-- **Product approximation bound**: If `|a k - b k| < δ` and `|a k| ≤ 1`, `|b k| ≤ 1`
for all `k` in a finite set `s`, then `|∏ a k - ∏ b k| ≤ |s| * δ`.

The proof uses the telescoping identity:
`a_i * P - b_i * Q = a_i * (P - Q) + (a_i - b_i) * Q` where `P = ∏_{k∈s} a_k`, `Q = ∏_{k∈s} b_k`. -/
lemma prod_approx_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ) {δ : ℝ}
    (h_bound_a : ∀ k ∈ s, |a k| ≤ 1) (h_bound_b : ∀ k ∈ s, |b k| ≤ 1)
    (h_approx : ∀ k ∈ s, |a k - b k| < δ) :
    |∏ k ∈ s, a k - ∏ k ∈ s, b k| ≤ (s.card : ℝ) * δ := by
  induction s using Finset.induction with
  | empty =>
    simp
  | insert i s his ih =>
    rw [Finset.prod_insert his, Finset.prod_insert his]
    have ha_i : |a i| ≤ 1 := h_bound_a i (Finset.mem_insert_self i s)
    have h_approx_i : |a i - b i| < δ := h_approx i (Finset.mem_insert_self i s)
    have h_bound_a_s : ∀ k ∈ s, |a k| ≤ 1 :=
      fun k hk => h_bound_a k (Finset.mem_insert_of_mem hk)
    have h_bound_b_s : ∀ k ∈ s, |b k| ≤ 1 :=
      fun k hk => h_bound_b k (Finset.mem_insert_of_mem hk)
    have h_approx_s : ∀ k ∈ s, |a k - b k| < δ :=
      fun k hk => h_approx k (Finset.mem_insert_of_mem hk)
    have h_ih := ih h_bound_a_s h_bound_b_s h_approx_s
    set P := ∏ k ∈ s, a k with hP
    set Q := ∏ k ∈ s, b k with hQ
    have hQ_bound : |Q| ≤ 1 := abs_prod_le_one s b h_bound_b_s
    -- Telescoping: a_i * P - b_i * Q = a_i * (P - Q) + (a_i - b_i) * Q
    have h_eq : a i * P - b i * Q = a i * (P - Q) + (a i - b i) * Q := by ring
    rw [h_eq]
    have hδ_nonneg : 0 ≤ δ := by linarith [h_approx_i, abs_nonneg (a i - b i)]
    -- Chain of inequalities
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul]
    -- Goal: |a i| * |P - Q| + |a i - b i| * |Q| ≤ (insert i s).card * δ
    have h1 : |a i| * |P - Q| ≤ 1 * |P - Q| :=
      mul_le_mul_of_nonneg_right ha_i (abs_nonneg _)
    have h2 : |a i - b i| * |Q| ≤ δ * |Q| :=
      mul_le_mul_of_nonneg_right (h_approx_i.le) (abs_nonneg _)
    have h3 : δ * |Q| ≤ δ * 1 :=
      mul_le_mul_of_nonneg_left hQ_bound hδ_nonneg
    have h_sum : |a i| * |P - Q| + |a i - b i| * |Q| ≤ |P - Q| + δ := by
      nlinarith
    refine le_trans h_sum ?_
    -- Goal: |P - Q| + δ ≤ (insert i s).card * δ
    have h_ih' : |P - Q| + δ ≤ (s.card : ℝ) * δ + δ := by nlinarith
    have h_card_eq : (s.card : ℝ) * δ + δ = ((insert i s).card : ℝ) * δ := by
      rw [Finset.card_insert_of_notMem his]
      push_cast
      ring
    rw [← h_card_eq]
    exact h_ih'

end HornikApproximation
