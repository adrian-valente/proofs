module

public import CybenkoApproximation.Measure
public import CybenkoApproximation.Sigmoidal
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Cybenko (1989), Lemma 1: the dominated-convergence half

This file proves the dominated-convergence half of Lemma 1 from

* George Cybenko, *Approximation by Superpositions of a Sigmoidal Function*,
  Mathematics of Control, Signals, and Systems 2 (1989), 303–314.

Lemma 1 states that a bounded measurable sigmoidal activation `σ` is
discriminatory: the only finite signed Borel measure `μ` on the unit cube
`I_n = [0,1]ⁿ` satisfying `∫ᵛ x, σ(yᵀx + θ) dμ = 0` for all weight vectors `y`
and thresholds `θ` is the zero measure.

The proof has two halves.  This file proves the **dominated-convergence
half**: assuming `μ` annihilates all ridge functions, we show that `μ`
vanishes on every open halfspace `{x | yᵀx + θ > 0}` and every hyperplane
`{x | yᵀx + θ = 0}`.  The argument scales the weights `(y, θ)` by `k → ∞`
with an additional bias `φ`, applies the dominated convergence theorem to
the scaled ridge integrals (which are all zero by hypothesis), and evaluates
the limiting integral as `μ(halfspace) + σ(φ) · μ(hyperplane)`.  Choosing two
biases `φ₁`, `φ₂` with `σ(φ₁) ≠ σ(φ₂)` (possible because `σ` is sigmoidal,
hence nonconstant) and subtracting forces both terms to vanish.

The remaining half of Lemma 1 (deducing `μ = 0` from vanishing on all
halfspaces and hyperplanes) is proved in `DiscriminatoryFourier.lean`.
-/

@[expose] public section

namespace CybenkoApproximation

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

variable {n : ℕ}

/-! ## Scaling identity for ridge functions -/

section scalingIdentity

/-- The scaled ridge function `ridge σ ((k:ℝ) • y) ((k:ℝ)*θ + φ)` evaluated at
`x` equals `σ (k * (yᵀx + θ) + φ)`.  This is the key algebraic identity that
connects the scaling of weights and bias to the scaling of the argument of
`σ` used in `IsSigmoidal.tendsto_scaling`. -/
theorem ridge_smul_add_apply (σ : ℝ → ℝ) (y : Fin n → ℝ) (θ φ : ℝ) (k : ℕ)
    (x : Fin n → ℝ) :
    ridge σ ((k : ℝ) • y) ((k : ℝ) * θ + φ) x =
      σ ((k : ℝ) * (∑ i, y i * x i + θ) + φ) := by
  unfold ridge
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  calc
    ∑ i, (k : ℝ) * y i * x i + ((k : ℝ) * θ + φ)
        = ((k : ℝ) * ∑ i, y i * x i) + ((k : ℝ) * θ + φ) := by
      simp [Finset.mul_sum, mul_assoc]
    _ = (k : ℝ) * (∑ i, y i * x i + θ) + φ := by ring

end scalingIdentity

/-! ## Measurability of halfspaces and hyperplanes on the cube -/

section measurability

/-- The affine functional `x ↦ ∑ i, y i * x.1 i + θ` on the unit cube is
measurable (it is continuous, hence measurable). -/
theorem measurable_affine_on_cube (y : Fin n → ℝ) (θ : ℝ) :
    Measurable (fun x : unitCube n => ∑ i, y i * x.1 i + θ) := by
  refine Measurable.add ?_ measurable_const
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.mul measurable_const ?_
  exact (measurable_pi_apply i).comp measurable_subtypeVal

/-- The open halfspace `{x | 0 < ∑ i, y i * x.1 i + θ}` is a measurable subset
of the unit cube. -/
theorem measurableSet_halfspace (y : Fin n → ℝ) (θ : ℝ) :
    MeasurableSet {x : unitCube n | 0 < ∑ i, y i * x.1 i + θ} :=
  measurableSet_lt measurable_const (measurable_affine_on_cube y θ)

/-- The hyperplane `{x | ∑ i, y i * x.1 i + θ = 0}` is a measurable subset of
the unit cube. -/
theorem measurableSet_hyperplane (y : Fin n → ℝ) (θ : ℝ) :
    MeasurableSet {x : unitCube n | ∑ i, y i * x.1 i + θ = 0} :=
  measurableSet_eq_fun (measurable_affine_on_cube y θ) measurable_const

end measurability

/-! ## Indicator-integral lemmas for signed measures -/

section indicatorIntegrals

variable {X : Type*} [MeasurableSpace X] (μ : SignedMeasure X)

/-- For a signed measure `μ`, a measurable set `s`, and a constant `c : ℝ`,
the vector integral of the indicator of `s` times the constant `c` equals
`μ s * c`.  This is the specialization of `VectorMeasure.integral_indicator_const`
to the `∂<•μ` pairing (where `B = (lsmul ℝ ℝ).flip`, so `B c (μ s) = μ s * c`). -/
theorem integral_indicator_const_signedMeasure (s : Set X) (hs : MeasurableSet s)
    (c : ℝ) [IsFiniteMeasure (μ.variation.restrict s)] :
    ∫ᵛ x, s.indicator (fun _ : X => c) x ∂<•μ = μ s * c := by
  -- `VectorMeasure.integral_indicator_const` gives the result for a generic
  -- pairing `B`.  The goal uses `∂<•μ` which forces `B = (lsmul ℝ ℝ).flip`.
  -- We need to help Lean infer the `CompleteSpace` instance for `ℝ`.
  have := VectorMeasure.integral_indicator_const (μ := μ) (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
    (e := c) (s := s) (s_meas := hs)
  simpa [mul_comm] using this

/-- The constant function `fun _ => c` is integrable with respect to any
signed measure (its variation is a finite measure). -/
theorem integrable_const_signedMeasure (c : ℝ) : μ.Integrable (fun _ : X => c) := by
  set_option linter.style.haveILetI false in
  haveI : IsFiniteMeasure μ.variation := isFiniteMeasure_variation μ
  exact integrable_const c

/-- The indicator of a measurable set times a constant is integrable with
respect to any signed measure. -/
theorem integrable_indicator_const_signedMeasure (s : Set X) (hs : MeasurableSet s)
    (c : ℝ) : μ.Integrable (s.indicator (fun _ : X => c)) := by
  set_option linter.style.haveILetI false in
  haveI : IsFiniteMeasure μ.variation := isFiniteMeasure_variation μ
  have h_meas : AEStronglyMeasurable (s.indicator (fun _ : X => c)) μ.variation :=
    (measurable_const.indicator hs).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ.variation, ‖s.indicator (fun _ : X => c) x‖ ≤ |c| := by
    filter_upwards with x
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx]
  exact MeasureTheory.Integrable.of_bound h_meas |c| h_bound

end indicatorIntegrals

/-! ## The limiting function and its integral -/

section limitingIntegral

variable (σ : ℝ → ℝ) (y : Fin n → ℝ) (θ φ : ℝ)

/-- The pointwise limit of the scaled ridge functions
`k ↦ ridge σ ((k:ℝ) • y) ((k:ℝ)*θ + φ) x.1` as `k : ℕ → ∞`.
The limit is `1` on the open halfspace, `0` on the opposite halfspace, and
`σ φ` on the hyperplane. -/
noncomputable def limitingFunction (x : unitCube n) : ℝ :=
  if ∑ i, y i * x.1 i + θ > 0 then 1
  else if ∑ i, y i * x.1 i + θ < 0 then 0
  else σ φ

/-- The limiting function can be written as the sum of two indicator
functions: the indicator of the open halfspace (with value `1`) plus the
indicator of the hyperplane (with value `σ φ`). -/
theorem limitingFunction_eq_indicator_add_indicator (x : unitCube n) :
    limitingFunction σ y θ φ x =
      ({x : unitCube n | 0 < ∑ i, y i * x.1 i + θ}).indicator (fun _ => (1 : ℝ)) x +
      ({x : unitCube n | ∑ i, y i * x.1 i + θ = 0}).indicator (fun _ => σ φ) x := by
  unfold limitingFunction
  set t := ∑ i, y i * x.1 i + θ with ht
  -- Evaluate the indicators at the specific point x
  have h_ind_pos : ({x : unitCube n | 0 < ∑ i, y i * x.1 i + θ}).indicator (fun _ => (1 : ℝ)) x =
      if t > 0 then (1 : ℝ) else 0 := by
    simp [Set.indicator_apply, ht]
  have h_ind_zero : ({x : unitCube n | ∑ i, y i * x.1 i + θ = 0}).indicator (fun _ => σ φ) x =
      if t = 0 then σ φ else 0 := by
    simp [Set.indicator_apply, ht]
  rw [h_ind_pos, h_ind_zero]
  by_cases hpos : t > 0
  · have hneq : t ≠ 0 := by linarith
    simp [hpos, hneq]
  · by_cases hneg : t < 0
    · have hneq : t ≠ 0 := by linarith
      simp [hpos, hneg, hneq]
    · have heq : t = 0 := by linarith
      simp [heq]

/-- For a sigmoidal `σ`, the scaled ridge functions converge pointwise to the
limiting function. -/
theorem tendsto_scaled_ridge (hσ : IsSigmoidal σ) (x : unitCube n) :
    Tendsto (fun k : ℕ => ridge σ ((k : ℝ) • y) ((k : ℝ) * θ + φ) x.1) atTop
      (𝓝 (limitingFunction σ y θ φ x)) := by
  set t := ∑ i, y i * x.1 i + θ with ht
  have h_eq : (fun k : ℕ => ridge σ ((k : ℝ) • y) ((k : ℝ) * θ + φ) x.1) =
      (fun k : ℕ => σ ((k : ℝ) * t + φ)) := by
    ext k
    rw [ridge_smul_add_apply σ y θ φ k x.1, ht]
  rw [h_eq]
  -- hσ.tendsto_scaling t φ gives exactly the limit we need
  simpa [limitingFunction, ht] using hσ.tendsto_scaling t φ

end limitingIntegral

/-! ## Main theorem: halfspace and hyperplane vanishing -/

section mainTheorem

/-- **Dominated-convergence half of Cybenko's Lemma 1.**

Let `σ` be a sigmoidal, measurable, bounded activation, and let `μ` be a
finite signed measure on the unit cube that annihilates every restricted ridge
function: `∫ᵛ x, ridge σ y θ x.1 ∂<•μ = 0` for all `y`, `θ`.  Then for every
`y`, `θ`, the measure `μ` vanishes on the open halfspace
`{x | 0 < yᵀx + θ}` and on the hyperplane `{x | yᵀx + θ = 0}`. -/
theorem halfspace_and_hyperplane_vanishing
    {σ : ℝ → ℝ} (hσ : IsSigmoidal σ) (hmeas : Measurable σ)
    (hbound : ∃ C : ℝ, ∀ x : ℝ, |σ x| ≤ C)
    (μ : SignedMeasure (unitCube n))
    (hμ : ∀ (y : Fin n → ℝ) (θ : ℝ), ∫ᵛ x, ridge σ y θ x.1 ∂<•μ = 0)
    (y : Fin n → ℝ) (θ : ℝ) :
    μ {x : unitCube n | 0 < ∑ i, y i * x.1 i + θ} = 0 ∧
    μ {x : unitCube n | ∑ i, y i * x.1 i + θ = 0} = 0 := by
  rcases hbound with ⟨C, hC⟩
  set_option linter.style.haveILetI false in
  haveI : IsFiniteMeasure μ.variation := isFiniteMeasure_variation μ
  -- Choose two biases φ₁, φ₂ with σ φ₁ ≠ σ φ₂ (σ is nonconstant).
  obtain ⟨φ₁, φ₂, hφ_ne⟩ := hσ.exists_ne
  -- For each bias φ, the DCT gives: μ(halfspace) + σ φ * μ(hyperplane) = 0.
  have h_limit (φ : ℝ) : μ {x : unitCube n | 0 < ∑ i, y i * x.1 i + θ} +
      σ φ * μ {x : unitCube n | ∑ i, y i * x.1 i + θ = 0} = 0 := by
    -- Define the scaled functions F_k(x) = ridge σ (k•y) (k*θ+φ) x.1
    set F : ℕ → unitCube n → ℝ := fun k x =>
      ridge σ ((k : ℝ) • y) ((k : ℝ) * θ + φ) x.1 with hF
    set f : unitCube n → ℝ := limitingFunction σ y θ φ with hf
    -- The constant bound function
    set bound : unitCube n → ℝ := fun _ => C with hbound_def
    -- Step 1: Each F k is AEStronglyMeasurable w.r.t. μ.variation
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μ.variation := by
      intro k
      have h_meas : Measurable (F k) := by
        unfold F ridge
        refine hmeas.comp ?_
        refine Measurable.add ?_ measurable_const
        refine Finset.measurable_sum _ fun i _ => ?_
        refine Measurable.mul measurable_const ?_
        exact (measurable_pi_apply i).comp measurable_subtypeVal
      exact h_meas.aestronglyMeasurable
    -- Step 1b: Each F k is integrable (using the lemma from Measure.lean)
    have hF_int : ∀ k : ℕ, μ.Integrable (F k) := by
      intro k
      unfold F
      exact integrable_restricted_ridge_of_bounded_measurable σ hmeas ⟨C, hC⟩
        ((k : ℝ) • y) ((k : ℝ) * θ + φ) μ
    -- Step 2: The constant bound C is integrable w.r.t. μ.variation
    have h_bound_int : Integrable bound μ.variation := by
      unfold bound
      exact integrable_const C
    -- Step 3: |F k x| ≤ C for all k, x
    have h_bound : ∀ k : ℕ, ∀ᵐ x ∂μ.variation, ‖F k x‖ ≤ bound x := by
      intro k
      filter_upwards with x
      unfold F bound ridge
      rw [Real.norm_eq_abs]
      exact hC _
    -- Step 4: Pointwise convergence F k x → f x
    have h_lim : ∀ᵐ x ∂μ.variation,
        Tendsto (fun k : ℕ => F k x) atTop (𝓝 (f x)) := by
      filter_upwards with x
      unfold F f
      exact tendsto_scaled_ridge σ y θ φ hσ x
    -- Step 5: Apply dominated convergence (VectorMeasure version)
    have h_dct : Tendsto (fun k : ℕ => ∫ᵛ x, F k x ∂<•μ) atTop
        (𝓝 (∫ᵛ x, f x ∂<•μ)) :=
      VectorMeasure.tendsto_integral_of_dominated_convergence
        (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip) bound hF_meas h_bound_int h_bound h_lim
    -- Step 6: But each integral ∫ᵛ x, F k x ∂<•μ = 0 by hypothesis hμ
    have h_zero : ∀ k : ℕ, ∫ᵛ x, F k x ∂<•μ = 0 := by
      intro k
      unfold F
      simpa using hμ ((k : ℝ) • y) ((k : ℝ) * θ + φ)
    -- Therefore the limit is 0
    have h_limit_zero : ∫ᵛ x, f x ∂<•μ = 0 := by
      have h_seq_eq : (fun k : ℕ => ∫ᵛ x, F k x ∂<•μ) = (fun _ => (0 : ℝ)) := by
        ext k; exact h_zero k
      rw [h_seq_eq] at h_dct
      exact tendsto_nhds_unique h_dct tendsto_const_nhds
    -- Step 7: Compute ∫ᵛ x, f x ∂<•μ in terms of μ applied to sets
    -- f x = indicator(halfspace, 1)(x) + indicator(hyperplane, σ φ)(x)
    have h_f_eq : f = (fun x =>
      ({x : unitCube n | 0 < ∑ i, y i * x.1 i + θ}).indicator (fun _ => (1 : ℝ)) x +
      ({x : unitCube n | ∑ i, y i * x.1 i + θ = 0}).indicator (fun _ => σ φ) x) := by
      ext x
      unfold f
      exact limitingFunction_eq_indicator_add_indicator σ y θ φ x
    rw [h_f_eq] at h_limit_zero
    -- Now compute the integral of the sum
    set s_pos := {x : unitCube n | 0 < ∑ i, y i * x.1 i + θ} with hs_pos
    set s_zero := {x : unitCube n | ∑ i, y i * x.1 i + θ = 0} with hs_zero
    have hs_pos_meas : MeasurableSet s_pos := measurableSet_halfspace y θ
    have hs_zero_meas : MeasurableSet s_zero := measurableSet_hyperplane y θ
    have h_int_pos : μ.Integrable (s_pos.indicator (fun _ : unitCube n => (1 : ℝ))) :=
      integrable_indicator_const_signedMeasure μ s_pos hs_pos_meas 1
    have h_int_zero : μ.Integrable (s_zero.indicator (fun _ : unitCube n => σ φ)) :=
      integrable_indicator_const_signedMeasure μ s_zero hs_zero_meas (σ φ)
    have h_sum : ∫ᵛ x, (fun x => s_pos.indicator (fun _ : unitCube n => (1 : ℝ)) x +
        s_zero.indicator (fun _ : unitCube n => σ φ) x) x ∂<•μ =
        (∫ᵛ x, s_pos.indicator (fun _ : unitCube n => (1 : ℝ)) x ∂<•μ) +
        (∫ᵛ x, s_zero.indicator (fun _ : unitCube n => σ φ) x ∂<•μ) := by
      simpa [Pi.add_apply] using
        VectorMeasure.integral_add (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip) h_int_pos h_int_zero
    rw [h_sum] at h_limit_zero
    have h_int_pos_val : ∫ᵛ x, s_pos.indicator (fun _ : unitCube n => (1 : ℝ)) x ∂<•μ =
        μ s_pos * (1 : ℝ) := by
      set_option linter.style.haveILetI false in
      haveI : IsFiniteMeasure (μ.variation.restrict s_pos) := inferInstance
      exact integral_indicator_const_signedMeasure μ s_pos hs_pos_meas 1
    have h_int_zero_val : ∫ᵛ x, s_zero.indicator (fun _ : unitCube n => σ φ) x ∂<•μ =
        μ s_zero * σ φ := by
      set_option linter.style.haveILetI false in
      haveI : IsFiniteMeasure (μ.variation.restrict s_zero) := inferInstance
      exact integral_indicator_const_signedMeasure μ s_zero hs_zero_meas (σ φ)
    rw [h_int_pos_val, h_int_zero_val] at h_limit_zero
    -- h_limit_zero : μ s_pos * 1 + μ s_zero * σ φ = 0
    -- Simplify: μ s_pos + σ φ * μ s_zero = 0
    simp [hs_pos, hs_zero, mul_comm] at h_limit_zero ⊢
    exact h_limit_zero
  -- Now we have: for all φ, μ(halfspace) + σ φ * μ(hyperplane) = 0
  -- Apply with φ₁ and φ₂ and subtract
  have h1 := h_limit φ₁
  have h2 := h_limit φ₂
  -- h1: A + σ φ₁ * B = 0
  -- h2: A + σ φ₂ * B = 0
  -- where A = μ(halfspace), B = μ(hyperplane)
  set A := μ {x : unitCube n | 0 < ∑ i, y i * x.1 i + θ} with hA
  set B := μ {x : unitCube n | ∑ i, y i * x.1 i + θ = 0} with hB
  have h1' : A + σ φ₁ * B = 0 := h1
  have h2' : A + σ φ₂ * B = 0 := h2
  -- Subtract: (σ φ₁ - σ φ₂) * B = 0
  have h_sub : (σ φ₁ - σ φ₂) * B = 0 := by
    linarith
  -- Since σ φ₁ ≠ σ φ₂, we have σ φ₁ - σ φ₂ ≠ 0, hence B = 0
  have h_factor_ne_zero : σ φ₁ - σ φ₂ ≠ 0 := by
    intro hzero
    apply hφ_ne
    linarith
  have hB_zero : B = 0 := by
    rcases mul_eq_zero.mp h_sub with (h | h)
    · exfalso; exact h_factor_ne_zero h
    · exact h
  -- Then A = 0 follows from h1'
  have hA_zero : A = 0 := by
    rw [hB_zero] at h1'
    simp at h1'
    exact h1'
  exact And.intro hA_zero hB_zero

end mainTheorem

/-! ## Total-mass consequence -/

section totalMass

/-- **Total-mass consequence**: if `μ` annihilates all ridge functions for a
bounded measurable sigmoidal `σ`, then the total mass `μ univ` is zero.
This follows from the halfspace vanishing with `y = 0` and `θ > 0`, where the
halfspace `{x | 0 < 0·x + θ}` is the whole cube. -/
theorem total_mass_zero
    {σ : ℝ → ℝ} (hσ : IsSigmoidal σ) (hmeas : Measurable σ)
    (hbound : ∃ C : ℝ, ∀ x : ℝ, |σ x| ≤ C)
    (μ : SignedMeasure (unitCube n))
    (hμ : ∀ (y : Fin n → ℝ) (θ : ℝ), ∫ᵛ x, ridge σ y θ x.1 ∂<•μ = 0) :
    μ Set.univ = 0 := by
  -- Use y = 0, θ = 1. Then ∑ i, 0 * x i + 1 = 1 > 0 for all x,
  -- so the halfspace is the whole cube.
  let y : Fin n → ℝ := fun _ => 0
  let θ : ℝ := 1
  have h_half : μ {x : unitCube n | 0 < ∑ i, y i * x.1 i + θ} = 0 :=
    (halfspace_and_hyperplane_vanishing hσ hmeas hbound μ hμ y θ).1
  -- But {x | 0 < ∑ i, 0 * x i + 1} = univ
  have h_set_eq : {x : unitCube n | 0 < ∑ i, y i * x.1 i + θ} = Set.univ := by
    ext x
    simp [y, θ]
  rw [h_set_eq] at h_half
  exact h_half

end totalMass

end CybenkoApproximation
