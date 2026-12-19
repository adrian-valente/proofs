module

public import Mathlib

/-!
# Cybenko (1989), "Approximation by superpositions of a sigmoidal function": sigmoidal functions

This file formalizes the notion of a **sigmoidal function** from Section 2 of

* George Cybenko, *Approximation by Superpositions of a Sigmoidal Function*,
  Mathematics of Control, Signals, and Systems 2 (1989), 303–314.

Cybenko calls `σ : ℝ → ℝ` *sigmoidal* if `σ x → 1` as `x → +∞` and
`σ x → 0` as `x → -∞` (Section 2, first paragraph).  We prove the elementary
properties needed for the paper's Lemma 1 and Theorem 2:

* `IsSigmoidal.exists_ne`: a sigmoidal function is nonconstant — there are
  two arguments at which it takes different values;
* `IsSigmoidal.bounded_of_continuous`: a continuous sigmoidal function is
  bounded on all of `ℝ` (combining compact-interval boundedness with the
  eventual bounds near `±∞`);
* `IsSigmoidal.measurable_of_continuous` and
  `IsSigmoidal.aestronglyMeasurable_of_continuous`: continuity implies
  (ae strong) measurability;
* `IsSigmoidal.tendsto_scaling_pos` / `_neg` / `_scaling`: the pointwise
  limit as `k : ℕ → ∞` of `σ (k * t + φ)` is `1` when `t > 0`, `0` when
  `t < 0`, and `σ φ` when `t = 0` — the scaling behavior of ridge functions
  `x ↦ σ (k • (yᵀx + θ) + φ)` used in Cybenko's Lemma 1 (here `t` plays the
  role of `yᵀx + θ`, and `k • t = (k : ℝ) * t` for `k : ℕ`);
* `bounded_scaling` and `tendsto_scaling_and_bounded`: DCT-ready packages
  combining the pointwise limit with an explicit uniform bound.  Boundedness
  does **not** follow from `IsSigmoidal σ` alone (e.g. `σ` could have a tall
  narrow spike at a finite point); it must be assumed as an explicit
  hypothesis.
-/

@[expose] public section

namespace CybenkoApproximation

open Filter Set Metric
open scoped Topology

variable {n : ℕ}

/-- A function `σ : ℝ → ℝ` is **sigmoidal** in the sense of Cybenko (1989,
Section 2) if `σ x → 1` as `x → +∞` and `σ x → 0` as `x → -∞`. -/
def IsSigmoidal (σ : ℝ → ℝ) : Prop :=
  Tendsto σ atTop (𝓝 1) ∧ Tendsto σ atBot (𝓝 0)

/-- A sigmoidal function is **nonconstant**: there exist two arguments `a`, `b`
with `σ a ≠ σ b`.  Indeed, near `+∞` the values eventually exceed `1/2` while
near `-∞` they eventually fall below `1/2`, so any `a` large enough and `b`
small enough work. -/
theorem IsSigmoidal.exists_ne {σ : ℝ → ℝ} (hσ : IsSigmoidal σ) : ∃ a b, σ a ≠ σ b := by
  rcases hσ with ⟨htop, hbot⟩
  have htop' : ∀ᶠ x in atTop, (1 / 2 : ℝ) < σ x ∧ σ x < 2 :=
    htop.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hbot' : ∀ᶠ x in atBot, (-1 : ℝ) < σ x ∧ σ x < 1 / 2 :=
    hbot.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  rcases htop'.exists with ⟨a, ha⟩
  rcases hbot'.exists with ⟨b, hb⟩
  refine ⟨a, b, ?_⟩
  rcases ha with ⟨ha_low, ha_high⟩
  rcases hb with ⟨hb_low, hb_high⟩
  linarith

/-- A continuous sigmoidal function is **bounded on all of `ℝ`**: there is a
constant `C` with `|σ x| ≤ C` for every `x`.  The proof combines the eventual
bounds near `±∞` (from the sigmoidal property: `|σ x| ≤ 2` for large `x` and
`|σ x| ≤ 1` for very negative `x`) with boundedness on the remaining compact
interval (from continuity via `IsCompact.bddAbove_image` /
`IsCompact.bddBelow_image`). -/
theorem IsSigmoidal.bounded_of_continuous {σ : ℝ → ℝ} (hσ : IsSigmoidal σ)
    (hcont : Continuous σ) : ∃ C : ℝ, ∀ x, |σ x| ≤ C := by
  rcases hσ with ⟨htop, hbot⟩
  -- Near +∞: |σ x - 1| < 1 eventually, hence |σ x| ≤ 2.
  have htop_abs : ∀ᶠ x in atTop, |σ x - 1| < 1 := by
    have h := (Metric.tendsto_nhds.mp htop) 1 (by norm_num)
    simpa [Real.dist_eq] using h
  have htop_bound : ∀ᶠ x in atTop, |σ x| ≤ 2 := by
    filter_upwards [htop_abs] with x hx
    have h := abs_sub_abs_le_abs_sub (σ x) 1
    -- h : |σ x| - |1| ≤ |σ x - 1|
    have h' : |σ x| - 1 ≤ |σ x - 1| := by simpa using h
    linarith
  rcases (eventually_atTop.mp htop_bound) with ⟨X, hX⟩
  -- Near -∞: |σ x - 0| < 1 eventually, hence |σ x| ≤ 1.
  have hbot_abs : ∀ᶠ x in atBot, |σ x| < 1 := by
    have h := (Metric.tendsto_nhds.mp hbot) 1 (by norm_num)
    simpa [Real.dist_eq, sub_zero] using h
  have hbot_bound : ∀ᶠ x in atBot, |σ x| ≤ 1 := by
    filter_upwards [hbot_abs] with x hx
    exact le_of_lt hx
  rcases (eventually_atBot.mp hbot_bound) with ⟨Y, hY⟩
  -- On the compact interval [Y, X], σ is bounded above and below.
  have hcompact : IsCompact (Icc Y X) := isCompact_Icc
  have hbddAbove : BddAbove (σ '' Icc Y X) :=
    hcompact.bddAbove_image hcont.continuousOn
  have hbddBelow : BddBelow (σ '' Icc Y X) :=
    hcompact.bddBelow_image hcont.continuousOn
  rcases bddAbove_def.mp hbddAbove with ⟨Cu, hCu⟩
  rcases bddBelow_def.mp hbddBelow with ⟨Cl, hCl⟩
  set M := max (max |Cu| |Cl|) 2 with hM
  refine ⟨M, fun x => ?_⟩
  by_cases hmem : x ∈ Icc Y X
  · -- x lies in the compact interval: use the bounds from compactness.
    have hCu' : σ x ≤ Cu := hCu (σ x) ⟨x, hmem, rfl⟩
    have hCl' : Cl ≤ σ x := hCl (σ x) ⟨x, hmem, rfl⟩
    have h_abs_le : |σ x| ≤ max |Cu| |Cl| := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · -- -(max |Cu| |Cl|) ≤ σ x
        have h_neg : -(max |Cu| |Cl|) ≤ -|Cl| := by
          have hle : |Cl| ≤ max |Cu| |Cl| := le_max_right _ _
          linarith
        have hCl_abs : -|Cl| ≤ Cl := neg_abs_le Cl
        linarith
      · -- σ x ≤ max |Cu| |Cl|
        have hCu_abs : Cu ≤ |Cu| := le_abs_self Cu
        have hle : |Cu| ≤ max |Cu| |Cl| := le_max_left _ _
        linarith
    have h_le_M : max |Cu| |Cl| ≤ M := by
      rw [hM]
      exact le_max_left _ _
    linarith
  · -- x lies outside [Y, X]: use the eventual bounds near ±∞.
    rw [mem_Icc] at hmem
    simp only [not_and_or, not_le] at hmem
    rcases hmem with (hx | hx)
    · -- x < Y
      have h := hY x (le_of_lt hx)
      have h_one_le_M : (1 : ℝ) ≤ M := by
        rw [hM]
        calc
          (1 : ℝ) ≤ 2 := by norm_num
          _ ≤ max (max |Cu| |Cl|) 2 := le_max_right _ _
      linarith
    · -- X < x
      have h := hX x (le_of_lt hx)
      have h_two_le_M : (2 : ℝ) ≤ M := by
        rw [hM]
        exact le_max_right _ _
      linarith

/-- A continuous function on `ℝ` is measurable (with respect to the Borel
sigma-algebra); in particular a continuous sigmoidal function is measurable on
all of `ℝ`. -/
theorem IsSigmoidal.measurable_of_continuous {σ : ℝ → ℝ} (hcont : Continuous σ) :
    Measurable σ :=
  hcont.measurable

/-- A continuous function on `ℝ` is ae strongly measurable with respect to any
measure; in particular a continuous sigmoidal function is. -/
theorem IsSigmoidal.aestronglyMeasurable_of_continuous {σ : ℝ → ℝ} (hcont : Continuous σ)
    (μ : MeasureTheory.Measure ℝ) : MeasureTheory.AEStronglyMeasurable σ μ :=
  hcont.aestronglyMeasurable

/-- For a sigmoidal `σ` and `t > 0`, the scaled function `k ↦ σ (k * t + φ)`
tends to `1` as `k : ℕ → ∞`, because `k * t + φ → +∞`.  This is the positive
case of the scaling behavior of ridge functions `x ↦ σ (k • (yᵀx + θ) + φ)`
used in Cybenko's Lemma 1, with `t` playing the role of `yᵀx + θ`. -/
theorem IsSigmoidal.tendsto_scaling_pos {σ : ℝ → ℝ} (hσ : IsSigmoidal σ) {t φ : ℝ}
    (ht : t > 0) : Tendsto (fun k : ℕ => σ ((k : ℝ) * t + φ)) atTop (𝓝 1) := by
  have h_inner : Tendsto (fun k : ℕ => (k : ℝ) * t + φ) atTop atTop := by
    refine Filter.tendsto_atTop_add_const_right atTop φ ?_
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const ht
  exact hσ.1.comp h_inner

/-- For a sigmoidal `σ` and `t < 0`, the scaled function `k ↦ σ (k * t + φ)`
tends to `0` as `k : ℕ → ∞`, because `k * t + φ → -∞`.  This is the negative
case of the scaling behavior of ridge functions used in Cybenko's Lemma 1. -/
theorem IsSigmoidal.tendsto_scaling_neg {σ : ℝ → ℝ} (hσ : IsSigmoidal σ) {t φ : ℝ}
    (ht : t < 0) : Tendsto (fun k : ℕ => σ ((k : ℝ) * t + φ)) atTop (𝓝 0) := by
  have h_inner : Tendsto (fun k : ℕ => (k : ℝ) * t + φ) atTop atBot := by
    refine Filter.tendsto_atBot_add_const_right atTop φ ?_
    exact (tendsto_mul_const_atBot_of_neg ht).mpr (tendsto_natCast_atTop_atTop (R := ℝ))
  exact hσ.2.comp h_inner

/-- The full pointwise scaling limit for a sigmoidal `σ`: as `k : ℕ → ∞`,
`σ (k * t + φ)` tends to `1` if `t > 0`, to `0` if `t < 0`, and to `σ φ` if
`t = 0`.  With `t = yᵀx + θ` this is the pointwise limit of the scaled ridge
functions `x ↦ σ (k • (yᵀx + θ) + φ)` (note `k • s = (k : ℝ) * s` for
`k : ℕ`) used in Cybenko's Lemma 1 and Theorem 2. -/
theorem IsSigmoidal.tendsto_scaling {σ : ℝ → ℝ} (hσ : IsSigmoidal σ) (t φ : ℝ) :
    Tendsto (fun k : ℕ => σ ((k : ℝ) * t + φ)) atTop
      (𝓝 (if t > 0 then 1 else if t < 0 then 0 else σ φ)) := by
  by_cases htpos : t > 0
  · simpa [htpos] using hσ.tendsto_scaling_pos (t := t) (φ := φ) htpos
  · by_cases htneg : t < 0
    · simpa [htpos, htneg] using hσ.tendsto_scaling_neg (t := t) (φ := φ) htneg
    · have ht0 : t = 0 := by linarith
      subst ht0
      simp

/-- If `σ` is bounded by `C`, then the scaled functions `k ↦ σ (k * t + φ)`
are uniformly bounded by the same `C` for every `k : ℕ`.  This provides the
dominating function (a constant, hence integrable on any finite-measure space)
needed for the dominated convergence theorem.  Note that boundedness does
**not** follow from `IsSigmoidal σ` alone; it must be assumed explicitly as a
hypothesis, as done here. -/
theorem bounded_scaling {σ : ℝ → ℝ} {C : ℝ} (hbound : ∀ x, |σ x| ≤ C) (t φ : ℝ) :
    ∀ k : ℕ, |σ ((k : ℝ) * t + φ)| ≤ C := by
  intro k
  exact hbound _

/-- DCT-ready package: for a sigmoidal `σ` that is additionally bounded by `C`,
the scaled functions `k ↦ σ (k * t + φ)` converge pointwise as `k : ℕ → ∞`
(to `1`, `0`, or `σ φ` depending on the sign of `t`) and are uniformly bounded
by `C`.  This is exactly the hypothesis pair needed to apply the dominated
convergence theorem to the scaled ridge functions in Cybenko's Lemma 1 /
Theorem 2. -/
theorem tendsto_scaling_and_bounded {σ : ℝ → ℝ} (hσ : IsSigmoidal σ)
    {C : ℝ} (hbound : ∀ x, |σ x| ≤ C) (t φ : ℝ) :
    (Tendsto (fun k : ℕ => σ ((k : ℝ) * t + φ)) atTop
      (𝓝 (if t > 0 then 1 else if t < 0 then 0 else σ φ))) ∧
    (∀ k : ℕ, |σ ((k : ℝ) * t + φ)| ≤ C) := by
  constructor
  · exact hσ.tendsto_scaling t φ
  · exact bounded_scaling hbound t φ

end CybenkoApproximation
