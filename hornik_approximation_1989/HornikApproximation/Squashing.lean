module

public import HornikApproximation.Basic

/-!
# Hornik (1989): squashing function properties

This file develops the properties of squashing functions (Definition 2.3) needed for the
main approximation theorems.  The key results are:

* **Boundedness**: `IsSquashing.abs_le_one` and `IsSquashing.bounded` — a squashing function
  takes values in `[0,1]`, hence `|Ψ x| ≤ 1` for all `x`.
* **Eventual bounds**: `IsSquashing.eventually_gt_one_sub` / `IsSquashing.eventually_lt` —
  for any `ε > 0`, eventually `Ψ x > 1 - ε` as `x → +∞` and `Ψ x < ε` as `x → -∞`.
* **Threshold existence**: `IsSquashing.exists_threshold` — for any `ε > 0` there is an
  `M > 0` with `Ψ(-M) < ε` and `Ψ(M) > 1 - ε`.  This is the key property used to
  approximate step functions by squashing functions.
* **Affine composition**: `IsSquashing.comp_affine_pos` — composing a squashing function
  with a strictly increasing affine map `x ↦ a·x + b` (`a > 0`) yields another squashing
  function.
* **Scaling limits**: `IsSquashing.tendsto_scaling_pos` / `_neg` / `tendsto_scaling` —
  the pointwise limit of `Ψ(k·t + φ)` as `k : ℕ → ∞` is `1` when `t > 0`, `0` when
  `t < 0`, and `Ψ φ` when `t = 0`.  This is the scaling behavior of ridge functions
  used in the approximation lemmas.
* **Uniform continuity on compacta**: `IsSquashing.uniformContinuousOn_of_continuous` —
  a continuous squashing function is uniformly continuous on any compact set.
* **Ridge function properties**: boundedness, measurability, and continuity of
  `x ↦ Ψ(A(x))` for affine `A` on `ℝ^r`.
-/

@[expose] public section

namespace HornikApproximation

open Filter Set Metric
open scoped Topology

variable {r : ℕ}

/-! ## Boundedness -/

/-- A squashing function is bounded in absolute value by `1`, since it takes values
in `[0,1]`. -/
theorem IsSquashing.abs_le_one {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) (x : ℝ) : |Ψ x| ≤ 1 := by
  have h0 := hΨ.zero_le x
  have h1 := hΨ.le_one x
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- A squashing function is bounded: there exists a constant `C` such that
`|Ψ x| ≤ C` for all `x`.  One may take `C = 1`. -/
theorem IsSquashing.bounded {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) : ∃ C : ℝ, ∀ x, |Ψ x| ≤ C := by
  refine ⟨1, fun x => hΨ.abs_le_one x⟩

/-- The image of a squashing function is contained in `[0,1]`. -/
theorem IsSquashing.image_subset_Icc {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) :
    Ψ '' Set.univ ⊆ Set.Icc (0 : ℝ) 1 := by
  intro y hy
  rcases hy with ⟨x, _, rfl⟩
  exact hΨ.1 x

/-! ## Eventual bounds near `±∞` -/

/-- For any `ε > 0`, eventually `Ψ x > 1 - ε` as `x → +∞`.
This follows from `Tendsto Ψ atTop (𝓝 1)` by taking the open interval
`(1 - ε, 1 + ε)` as a neighborhood of `1`. -/
theorem IsSquashing.eventually_gt_one_sub {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {ε : ℝ}
    (hε : ε > 0) : ∀ᶠ x in atTop, 1 - ε < Ψ x := by
  have h_nhds : Set.Ioo (1 - ε) (1 + ε) ∈ 𝓝 (1 : ℝ) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have h_event := hΨ.tendsto_atTop.eventually h_nhds
  filter_upwards [h_event] with x hx
  exact hx.1

/-- For any `ε > 0`, eventually `Ψ x < ε` as `x → -∞`.
This follows from `Tendsto Ψ atBot (𝓝 0)` by taking the open interval
`(-ε, ε)` as a neighborhood of `0`. -/
theorem IsSquashing.eventually_lt {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {ε : ℝ}
    (hε : ε > 0) : ∀ᶠ x in atBot, Ψ x < ε := by
  have h_nhds : Set.Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have h_event := hΨ.tendsto_atBot.eventually h_nhds
  filter_upwards [h_event] with x hx
  exact hx.2

/-- For any `ε > 0`, eventually `Ψ x < 1 + ε` as `x → +∞` (a trivial consequence
of `Ψ x ≤ 1`, but stated for symmetry). -/
theorem IsSquashing.eventually_lt_one_add {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {ε : ℝ}
    (hε : ε > 0) : ∀ᶠ x in atTop, Ψ x < 1 + ε := by
  filter_upwards [] with x
  have h := hΨ.le_one x
  linarith

/-- For any `ε > 0`, eventually `Ψ x > -ε` as `x → -∞` (a trivial consequence
of `0 ≤ Ψ x`, but stated for symmetry). -/
theorem IsSquashing.eventually_gt_neg {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {ε : ℝ}
    (hε : ε > 0) : ∀ᶠ x in atBot, -ε < Ψ x := by
  filter_upwards [] with x
  have h := hΨ.zero_le x
  linarith

/-! ## Threshold existence -/

/-- For any `ε > 0`, there exists `M > 0` such that `Ψ(-M) < ε` and `Ψ(M) > 1 - ε`.
This is the key property used to approximate step functions: by taking `M` large enough,
the squashing function is arbitrarily close to `0` on `(-∞, -M]` and arbitrarily close
to `1` on `[M, ∞)`. -/
theorem IsSquashing.exists_threshold {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {ε : ℝ}
    (hε : ε > 0) : ∃ M : ℝ, M > 0 ∧ Ψ (-M) < ε ∧ 1 - ε < Ψ M := by
  have htop := hΨ.eventually_gt_one_sub hε
  have hbot := hΨ.eventually_lt hε
  rcases eventually_atTop.mp htop with ⟨X, hX⟩
  rcases eventually_atBot.mp hbot with ⟨Y, hY⟩
  -- Choose M large enough so that M ≥ X and -M ≤ Y (i.e., M ≥ -Y), and M > 0.
  set M := |X| + |Y| + 1 with hM
  have hMpos : M > 0 := by
    rw [hM]
    have h1 : 0 ≤ |X| := abs_nonneg _
    have h2 : 0 ≤ |Y| := abs_nonneg _
    linarith
  have hMX : X ≤ M := by
    rw [hM]
    have h : X ≤ |X| := le_abs_self X
    have hYabs : 0 ≤ |Y| := abs_nonneg _
    linarith
  have hnegMY : -M ≤ Y := by
    rw [hM]
    have h : -|Y| ≤ Y := neg_abs_le Y
    have hXabs : 0 ≤ |X| := abs_nonneg _
    linarith
  refine ⟨M, hMpos, hY (-M) hnegMY, hX M hMX⟩

/-- A variant of `exists_threshold` giving a single threshold `M` such that
`Ψ x < ε` for all `x ≤ -M` and `Ψ x > 1 - ε` for all `x ≥ M`.  This uses
monotonicity to extend the pointwise bounds to rays. -/
theorem IsSquashing.exists_threshold_ray {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {ε : ℝ}
    (hε : ε > 0) : ∃ M : ℝ, M > 0 ∧ (∀ x ≤ -M, Ψ x < ε) ∧ (∀ x ≥ M, 1 - ε < Ψ x) := by
  rcases hΨ.exists_threshold hε with ⟨M, hMpos, hneg, hpos⟩
  refine ⟨M, hMpos, ?_, ?_⟩
  · intro x hx
    have hmono := hΨ.monotone hx
    linarith
  · intro x hx
    have hmono := hΨ.monotone hx
    linarith

/-! ## Affine composition on `ℝ` -/

/-- Composing a squashing function `Ψ` with a strictly increasing affine map
`x ↦ a·x + b` (where `a > 0`) yields another squashing function.
This is used to absorb the affine pre-activations of hidden units into the
activation function itself. -/
theorem IsSquashing.comp_affine_pos {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {a b : ℝ}
    (ha : a > 0) : IsSquashing (fun x => Ψ (a * x + b)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- maps into [0,1]
    intro x
    exact hΨ.1 (a * x + b)
  · -- monotone: x ↦ a*x + b is strictly increasing, Ψ is monotone
    have h_affine_mono : Monotone (fun x : ℝ => a * x + b) := by
      intro x y hxy
      nlinarith
    exact hΨ.monotone.comp h_affine_mono
  · -- tends to 1 at +∞: a*x + b → +∞ as x → +∞ (since a > 0)
    have h_inner : Tendsto (fun x : ℝ => a * x + b) atTop atTop := by
      have h_mul : Tendsto (fun x : ℝ => a * x) atTop atTop := by
        simpa [mul_comm] using tendsto_id.atTop_mul_const ha
      exact Filter.tendsto_atTop_add_const_right atTop b h_mul
    exact hΨ.tendsto_atTop.comp h_inner
  · -- tends to 0 at -∞: a*x + b → -∞ as x → -∞ (since a > 0)
    have h_inner : Tendsto (fun x : ℝ => a * x + b) atBot atBot := by
      have h_mul : Tendsto (fun x : ℝ => a * x) atBot atBot := by
        simpa [mul_comm] using tendsto_id.atBot_mul_const ha
      exact Filter.tendsto_atBot_add_const_right atBot b h_mul
    exact hΨ.tendsto_atBot.comp h_inner

/-! ## Scaling limits -/

/-- For a squashing function `Ψ` and `t > 0`, the scaled function
`k ↦ Ψ(k·t + φ)` tends to `1` as `k : ℕ → ∞`, because `k·t + φ → +∞`.
This is the positive case of the scaling behavior of ridge functions used in
the approximation lemmas. -/
theorem IsSquashing.tendsto_scaling_pos {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {t φ : ℝ}
    (ht : t > 0) : Tendsto (fun k : ℕ => Ψ ((k : ℝ) * t + φ)) atTop (𝓝 1) := by
  have h_inner : Tendsto (fun k : ℕ => (k : ℝ) * t + φ) atTop atTop := by
    refine Filter.tendsto_atTop_add_const_right atTop φ ?_
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const ht
  exact hΨ.tendsto_atTop.comp h_inner

/-- For a squashing function `Ψ` and `t < 0`, the scaled function
`k ↦ Ψ(k·t + φ)` tends to `0` as `k : ℕ → ∞`, because `k·t + φ → -∞`.
This is the negative case of the scaling behavior of ridge functions. -/
theorem IsSquashing.tendsto_scaling_neg {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {t φ : ℝ}
    (ht : t < 0) : Tendsto (fun k : ℕ => Ψ ((k : ℝ) * t + φ)) atTop (𝓝 0) := by
  have h_inner : Tendsto (fun k : ℕ => (k : ℝ) * t + φ) atTop atBot := by
    refine Filter.tendsto_atBot_add_const_right atTop φ ?_
    exact (tendsto_mul_const_atBot_of_neg ht).mpr (tendsto_natCast_atTop_atTop (R := ℝ))
  exact hΨ.tendsto_atBot.comp h_inner

/-- The full pointwise scaling limit for a squashing function `Ψ`: as `k : ℕ → ∞`,
`Ψ(k·t + φ)` tends to `1` if `t > 0`, to `0` if `t < 0`, and to `Ψ φ` if `t = 0`.
With `t = w·x + b` this is the pointwise limit of the scaled ridge functions
`x ↦ Ψ(k·(w·x + b) + φ)` used in the approximation lemmas. -/
theorem IsSquashing.tendsto_scaling {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) (t φ : ℝ) :
    Tendsto (fun k : ℕ => Ψ ((k : ℝ) * t + φ)) atTop
      (𝓝 (if t > 0 then 1 else if t < 0 then 0 else Ψ φ)) := by
  by_cases htpos : t > 0
  · simpa [htpos] using hΨ.tendsto_scaling_pos (t := t) (φ := φ) htpos
  · by_cases htneg : t < 0
    · simpa [htpos, htneg] using hΨ.tendsto_scaling_neg (t := t) (φ := φ) htneg
    · have ht0 : t = 0 := by linarith
      subst ht0
      simp

/-! ## Uniform continuity on compact sets -/

/-- A continuous squashing function is uniformly continuous on any compact set.
This follows from the general fact that a continuous function on a compact set
is uniformly continuous. -/
theorem IsSquashing.uniformContinuousOn_of_continuous {Ψ : ℝ → ℝ} (_hΨ : IsSquashing Ψ)
    (hcont : Continuous Ψ) {K : Set ℝ} (hK : IsCompact K) : UniformContinuousOn Ψ K :=
  hK.uniformContinuousOn_of_continuous hcont.continuousOn

/-! ## Ridge functions on `ℝ^r` -/

/-- A ridge function `x ↦ Ψ(A(x))` built from a squashing function `Ψ` and an
affine map `A` on `ℝ^r` is bounded between `0` and `1`. -/
theorem IsSquashing.ridge_zero_le {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ)
    (w : Fin r → ℝ) (b : ℝ) (x : Fin r → ℝ) : 0 ≤ Ψ (affineMap w b x) :=
  hΨ.zero_le _

/-- A ridge function `x ↦ Ψ(A(x))` built from a squashing function `Ψ` and an
affine map `A` on `ℝ^r` is bounded above by `1`. -/
theorem IsSquashing.ridge_le_one {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ)
    (w : Fin r → ℝ) (b : ℝ) (x : Fin r → ℝ) : Ψ (affineMap w b x) ≤ 1 :=
  hΨ.le_one _

/-- A ridge function `x ↦ Ψ(A(x))` is bounded in absolute value by `1`. -/
theorem IsSquashing.ridge_abs_le {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ)
    (w : Fin r → ℝ) (b : ℝ) (x : Fin r → ℝ) : |Ψ (affineMap w b x)| ≤ 1 :=
  hΨ.abs_le_one _

/-- A ridge function `x ↦ Ψ(A(x))` built from a squashing function `Ψ` is
measurable (since `Ψ` is monotone, hence measurable, and `A` is continuous). -/
theorem IsSquashing.ridge_measurable {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ)
    (w : Fin r → ℝ) (b : ℝ) : Measurable (fun x : Fin r → ℝ => Ψ (affineMap w b x)) :=
  hΨ.measurable.comp (measurable_affineMap w b)

/-- A ridge function `x ↦ Ψ(A(x))` built from a continuous squashing function `Ψ`
is continuous. -/
theorem IsSquashing.ridge_continuous {Ψ : ℝ → ℝ} (hcont : Continuous Ψ)
    (w : Fin r → ℝ) (b : ℝ) : Continuous (fun x : Fin r → ℝ => Ψ (affineMap w b x)) :=
  hcont.comp (continuous_affineMap w b)

end HornikApproximation
