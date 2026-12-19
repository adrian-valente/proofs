module

public import HornikApproximation.Basic
public import HornikApproximation.Squashing

/-!
# Gallant & White (1988): the cosine squasher

This file constructs the "cosine squasher" function from

* Gallant, S. I., & White, H. (1988). Learning in artificial neural networks:
  A statistical perspective. In *Proceedings of the IEEE International Conference
  on Neural Networks* (pp. I-355–I-360).

The cosine squasher is the key building block for Lemma A.3 of Hornik,
Stinchcombe & White (1989), which shows that any squashing function can
approximate `cos` on any compact interval.

## Definition

The cosine squasher `Ψ : ℝ → ℝ` is defined piecewise:

* `Ψ(x) = 0` for `x ≤ -π/2`
* `Ψ(x) = (1 + sin x) / 2` for `-π/2 ≤ x ≤ π/2`
* `Ψ(x) = 1` for `x ≥ π/2`

It rises continuously from 0 to 1 as `x` goes from `-π/2` to `π/2`, passing
through `1/2` at `x = 0`.

## Main results

* `cosineSquasher_isSquashing` — `Ψ` is a squashing function (Definition 2.3):
  monotone, maps into `[0,1]`, tends to 0 at `-∞` and 1 at `+∞`.
* `continuous_cosineSquasher` — `Ψ` is continuous on `ℝ`.
* `cosineSquasher_sub_cosineSquasher_neg_eq_sin` — on `[-π/2, π/2]`,
  `Ψ(x) - Ψ(-x) = sin x`.
* `cos_eq_on_Icc_neg_pi_pi` — on `[-π, π]`,
  `cos x = 2·Ψ(x + π/2) - 2·Ψ(x - π/2) - 1`.
* `cos_scaling_on_Icc` — for any `M > 0`, scaling the argument gives an
explicit finite linear combination of shifted copies of `Ψ` that equals
`cos(π·x/(2M))` on `[-M, M]`.
-/

@[expose] public section

namespace HornikApproximation

open Filter Set Metric
open scoped Topology Real

/-! ## Definition of the cosine squasher -/

/-- The **cosine squasher** function from Gallant & White (1988).

* `Ψ(x) = 0` for `x ≤ -π/2`
* `Ψ(x) = (1 + sin x) / 2` for `-π/2 ≤ x ≤ π/2`
* `Ψ(x) = 1` for `x ≥ π/2`

This is a continuous squashing function that rises from 0 to 1 on `[-π/2, π/2]`.
-/
noncomputable def cosineSquasher (x : ℝ) : ℝ :=
  if x ≤ -(π / 2) then 0
  else if x ≤ π / 2 then (1 + Real.sin x) / 2
  else 1

/-! ## Piecewise formulas -/

@[simp] theorem cosineSquasher_of_le_neg_pi_div_two {x : ℝ} (h : x ≤ -(π / 2)) :
    cosineSquasher x = 0 := by
  unfold cosineSquasher; simp [h]

theorem cosineSquasher_of_ge_pi_div_two {x : ℝ} (h : π / 2 ≤ x) :
    cosineSquasher x = 1 := by
  unfold cosineSquasher
  have hnot : ¬ x ≤ -(π / 2) := by linarith [Real.pi_pos]
  by_cases hle : x ≤ π / 2
  · -- x = π/2 (since h gives π/2 ≤ x)
    have h_eq : x = π / 2 := by linarith
    subst h_eq
    have hnot' : ¬ (π / 2 : ℝ) ≤ -(π / 2) := by linarith [Real.pi_pos]
    have hle' : (π / 2 : ℝ) ≤ π / 2 := le_refl _
    rw [ite_eq_right hnot', ite_eq_left hle']
    simp [Real.sin_pi_div_two]
  · -- x > π/2
    rw [ite_eq_right hnot, ite_eq_right hle]

theorem cosineSquasher_of_mem_Icc {x : ℝ} (h : x ∈ Set.Icc (-(π / 2)) (π / 2)) :
    cosineSquasher x = (1 + Real.sin x) / 2 := by
  rcases h with ⟨hleft, hright⟩
  unfold cosineSquasher
  by_cases hle : x ≤ -(π / 2)
  · -- Then x = -(π/2) (since hleft gives -(π/2) ≤ x)
    have h_eq : x = -(π / 2) := by linarith
    subst h_eq
    simp [Real.sin_neg, Real.sin_pi_div_two]
  · -- x > -(π/2), so the first condition is false
    simp [hle, hright]

/-! ## Values at key points -/

@[simp] theorem cosineSquasher_neg_pi_div_two : cosineSquasher (-(π / 2)) = 0 :=
  cosineSquasher_of_le_neg_pi_div_two (le_refl _)

@[simp] theorem cosineSquasher_pi_div_two : cosineSquasher (π / 2) = 1 := by
  unfold cosineSquasher
  have hnot : ¬ (π / 2 : ℝ) ≤ -(π / 2) := by linarith [Real.pi_pos]
  have hle : (π / 2 : ℝ) ≤ π / 2 := le_refl _
  rw [ite_eq_right hnot, ite_eq_left hle]
  simp [Real.sin_pi_div_two]

@[simp] theorem cosineSquasher_zero : cosineSquasher 0 = 1 / 2 := by
  unfold cosineSquasher
  have hnot_left : ¬ (0 : ℝ) ≤ -(π / 2) := by linarith [Real.pi_pos]
  have hle_right : (0 : ℝ) ≤ π / 2 := by linarith [Real.pi_pos]
  simp [hnot_left, hle_right, Real.sin_zero]

/-! ## Boundedness in `[0,1]` -/

theorem cosineSquasher_mem_Icc (x : ℝ) : cosineSquasher x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cosineSquasher
  split
  · -- x ≤ -(π/2): value is 0
    exact ⟨by norm_num, by norm_num⟩
  · split
    · -- -(π/2) < x ≤ π/2: value is (1 + sin x)/2
      have hlow : -1 ≤ Real.sin x := Real.neg_one_le_sin _
      have hhigh : Real.sin x ≤ 1 := Real.sin_le_one _
      constructor <;> nlinarith
    · -- x > π/2: value is 1
      exact ⟨by norm_num, by norm_num⟩

theorem cosineSquasher_zero_le (x : ℝ) : 0 ≤ cosineSquasher x :=
  (cosineSquasher_mem_Icc x).1

theorem cosineSquasher_le_one (x : ℝ) : cosineSquasher x ≤ 1 :=
  (cosineSquasher_mem_Icc x).2

/-! ## Monotonicity -/

theorem cosineSquasher_monotone : Monotone cosineSquasher := by
  intro a b hle
  by_cases hb_left : b ≤ -(π / 2)
  · -- b ≤ -π/2, so a ≤ b ≤ -π/2, both map to 0
    have ha_left : a ≤ -(π / 2) := by linarith
    simp [cosineSquasher_of_le_neg_pi_div_two ha_left,
      cosineSquasher_of_le_neg_pi_div_two hb_left]
  · -- b > -π/2
    by_cases ha_left : a ≤ -(π / 2)
    · -- a ≤ -π/2 < b: cosineSquasher a = 0 ≤ cosineSquasher b
      rw [cosineSquasher_of_le_neg_pi_div_two ha_left]
      exact cosineSquasher_zero_le b
    · -- a > -π/2
      by_cases ha_right : π / 2 < a
      · -- a > π/2, so b ≥ a > π/2, both map to 1
        have hb_right : π / 2 < b := by linarith
        rw [cosineSquasher_of_ge_pi_div_two (by linarith),
          cosineSquasher_of_ge_pi_div_two (by linarith)]
      · -- a ≤ π/2 (and a > -π/2)
        have ha_mid_right : a ≤ π / 2 := by linarith
        by_cases hb_right : π / 2 < b
        · -- a ∈ (-π/2, π/2], b > π/2: cosineSquasher a ≤ 1 = cosineSquasher b
          have hb_ge : π / 2 ≤ b := by linarith
          rw [cosineSquasher_of_ge_pi_div_two hb_ge]
          exact cosineSquasher_le_one a
        · -- both a, b ∈ (-π/2, π/2]
          have hb_mid_right : b ≤ π / 2 := by linarith
          have ha_mem : a ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, ha_mid_right⟩
          have hb_mem : b ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, hb_mid_right⟩
          have hsin_mono : MonotoneOn Real.sin (Set.Icc (-(π / 2)) (π / 2)) :=
            Real.strictMonoOn_sin.monotoneOn
          have hsin_le : Real.sin a ≤ Real.sin b :=
            hsin_mono ha_mem hb_mem hle
          rw [cosineSquasher_of_mem_Icc ha_mem, cosineSquasher_of_mem_Icc hb_mem]
          nlinarith

/-! ## Limits at `±∞` -/

theorem cosineSquasher_tendsto_atTop : Tendsto cosineSquasher atTop (𝓝 1) := by
  have heq : cosineSquasher =ᶠ[atTop] fun _ => (1 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (π / 2)] with x hx
    exact cosineSquasher_of_ge_pi_div_two hx
  exact heq.tendsto

theorem cosineSquasher_tendsto_atBot : Tendsto cosineSquasher atBot (𝓝 0) := by
  have heq : cosineSquasher =ᶠ[atBot] fun _ => (0 : ℝ) := by
    filter_upwards [Filter.eventually_le_atBot (-(π / 2))] with x hx
    exact cosineSquasher_of_le_neg_pi_div_two hx
  exact heq.tendsto

/-! ## The cosine squasher is a squashing function -/

/-- The cosine squasher is a squashing function (Hornik Definition 2.3):
monotone, maps into `[0,1]`, tends to 0 at `-∞` and 1 at `+∞`. -/
theorem cosineSquasher_isSquashing : IsSquashing cosineSquasher := by
  refine ⟨cosineSquasher_mem_Icc, cosineSquasher_monotone,
    cosineSquasher_tendsto_atTop, cosineSquasher_tendsto_atBot⟩

/-! ## Continuity -/

/-- The cosine squasher is continuous on `ℝ`.  The proof uses `Continuous.if_le`
for each of the two nested conditionals, with the boundary conditions verified
by evaluating `sin` at `±π/2`. -/
theorem continuous_cosineSquasher : Continuous cosineSquasher := by
  unfold cosineSquasher
  -- Inner conditional: if x ≤ π/2 then (1+sin x)/2 else 1
  have h_inner : Continuous (fun x : ℝ => if x ≤ π / 2 then (1 + Real.sin x) / 2 else 1) := by
    refine Continuous.if_le ?_ ?_ ?_ ?_ ?_
    · -- f' = (1+sin x)/2 is continuous
      continuity
    · -- g' = 1 is continuous
      continuity
    · -- f x = x is continuous
      continuity
    · -- g x = π/2 is continuous
      continuity
    · -- boundary: when x = π/2, (1+sin(π/2))/2 = 1
      intro x h_eq
      have hx : x = π / 2 := h_eq
      subst hx
      simp [Real.sin_pi_div_two]
  -- Outer conditional: if x ≤ -(π/2) then 0 else (inner)
  refine Continuous.if_le ?_ ?_ ?_ ?_ ?_
  · -- f' = 0 is continuous
    continuity
  · -- g' = inner is continuous
    exact h_inner
  · -- f x = x is continuous
    continuity
  · -- g x = -(π/2) is continuous
    continuity
  · -- boundary: when x = -(π/2), 0 = inner(x)
    intro x h_eq
    have hx : x = -(π / 2) := h_eq
    subst hx
    -- inner(-(π/2)): we need to evaluate the inner if at -(π/2).
    -- Since -(π/2) ≤ π/2 (because π > 0), the inner if takes the first branch.
    have hle : (-(π / 2) : ℝ) ≤ π / 2 := by linarith [Real.pi_pos]
    simp [hle, Real.sin_neg, Real.sin_pi_div_two]

/-! ## Relation to `sin` and `cos` on `[-π/2, π/2]` -/

/-- On `[-π/2, π/2]`, the cosine squasher equals `(1 + sin x) / 2`. -/
theorem cosineSquasher_eq_on_Icc {x : ℝ} (h : x ∈ Set.Icc (-(π / 2)) (π / 2)) :
    cosineSquasher x = (1 + Real.sin x) / 2 :=
  cosineSquasher_of_mem_Icc h

/-- On `[-π/2, π/2]`, `Ψ(x) - Ψ(-x) = sin x`.
This is the key identity relating the cosine squasher to the sine function. -/
theorem cosineSquasher_sub_cosineSquasher_neg_eq_sin {x : ℝ}
    (h : x ∈ Set.Icc (-(π / 2)) (π / 2)) :
    cosineSquasher x - cosineSquasher (-x) = Real.sin x := by
  have hneg : -x ∈ Set.Icc (-(π / 2)) (π / 2) := by
    rcases h with ⟨hleft, hright⟩
    constructor <;> linarith
  rw [cosineSquasher_eq_on_Icc h, cosineSquasher_eq_on_Icc hneg]
  rw [Real.sin_neg]
  ring

/-! ## Recovering `cos` on `[-π, π]` -/

/-- On `[-π, π]`, the cosine function can be expressed as a finite linear
combination of shifted copies of the cosine squasher:

`cos x = 2·Ψ(x + π/2) - 2·Ψ(x - π/2) - 1`

This identity is the core of Lemma A.3: it shows that `cos` on `[-π, π]`
belongs to the `Σ` class generated by `Ψ` (with the constant `-1` expressed as
`-2·Ψ(0)` since `Ψ(0) = 1/2`). -/
theorem cos_eq_on_Icc_neg_pi_pi {x : ℝ} (h : x ∈ Set.Icc (-π) π) :
    Real.cos x = 2 * cosineSquasher (x + π / 2) - 2 * cosineSquasher (x - π / 2) - 1 := by
  rcases h with ⟨hleft, hright⟩
  by_cases hpos : 0 ≤ x
  · -- x ∈ [0, π]
    have h_add : π / 2 ≤ x + π / 2 := by linarith
    have h_sub_mem : x - π / 2 ∈ Set.Icc (-(π / 2)) (π / 2) := by
      constructor <;> linarith
    rw [cosineSquasher_of_ge_pi_div_two h_add]
    rw [cosineSquasher_eq_on_Icc h_sub_mem]
    rw [Real.sin_sub_pi_div_two]
    ring
  · -- x ∈ [-π, 0)
    have h_neg : x ≤ 0 := by linarith
    have h_add_mem : x + π / 2 ∈ Set.Icc (-(π / 2)) (π / 2) := by
      constructor <;> linarith
    have h_sub : x - π / 2 ≤ -(π / 2) := by linarith
    rw [cosineSquasher_eq_on_Icc h_add_mem]
    rw [cosineSquasher_of_le_neg_pi_div_two h_sub]
    rw [Real.sin_add_pi_div_two]
    ring

/-! ## Scaling to arbitrary intervals `[-M, M]` -/

/-- For any `M > 0`, define the scaled function

`f_M(x) = 2·Ψ(π·x/(2M) + π/2) - 2·Ψ(π·x/(2M) - π/2) - 2·Ψ(0)`

Then `f_M(x) = cos(π·x/(2M))` for all `x ∈ [-M, M]`.

The function `f_M` is an explicit finite linear combination of shifted/scaled
copies of `Ψ` (with coefficients `2, -2, -2` and affine arguments
`π·x/(2M) + π/2`, `π·x/(2M) - π/2`, `0`), hence belongs to the one-dimensional
`Σ` class `Σ'(Ψ)`.  The constant term `-1` is expressed as `-2·Ψ(0)` since
`Ψ(0) = 1/2`.

By composing with the affine map `x ↦ 2M·x/π`, one recovers `cos x` on
`[-π/2, π/2]`.  For larger intervals, one can tile using the `2π`-periodicity
of `cos` and sum the contributions from each period. -/
theorem cos_scaling_on_Icc (M : ℝ) (hM : M > 0) (x : ℝ) (hx : x ∈ Set.Icc (-M) M) :
    Real.cos (π * x / (2 * M)) =
      2 * cosineSquasher (π * x / (2 * M) + π / 2)
      - 2 * cosineSquasher (π * x / (2 * M) - π / 2)
      - 2 * cosineSquasher 0 := by
  rw [cosineSquasher_zero]
  -- Goal: cos(π·x/(2M)) = 2·Ψ(π·x/(2M) + π/2) - 2·Ψ(π·x/(2M) - π/2) - 1
  set t := π * x / (2 * M) with ht
  have ht_mem : t ∈ Set.Icc (-π) π := by
    rcases hx with ⟨hx_left, hx_right⟩
    have hπ : 0 < π := Real.pi_pos
    have hM2 : 0 < 2 * M := by linarith
    constructor
    · -- -π ≤ t = π·x/(2M)
      dsimp [t]
      field_simp [hM2.ne.symm]
      nlinarith [Real.pi_pos]
    · -- t = π·x/(2M) ≤ π
      dsimp [t]
      field_simp [hM2.ne.symm]
      nlinarith [Real.pi_pos]
  -- Now use the identity on [-π, π]
  have hcos := cos_eq_on_Icc_neg_pi_pi ht_mem
  -- hcos : cos t = 2·Ψ(t + π/2) - 2·Ψ(t - π/2) - 1
  dsimp [t] at hcos ⊢
  -- Now hcos gives exactly the goal (after moving the -1 to the other side)
  linarith [hcos]

end HornikApproximation
