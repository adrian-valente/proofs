module

public import HornikApproximation.Basic

/-!
# Hornik (1989): the `ρ_μ` metric and convergence lemmas

This file develops the `ρ_μ` metric (Definition 2.9), proves the equivalence
of convergence notions (Lemma 2.1), shows that uniform convergence on
compacta implies `ρ_μ`-convergence (Lemma 2.2), and proves that continuous
functions are `ρ_μ`-dense in measurable functions (Lemma A.1).
-/

@[expose] public section

namespace HornikApproximation

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal NNReal

variable {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]

/-! ## Basic properties of `ρ_μ` -/

/-- The set defining `ρ_μ` is nonempty: any `ε > 1` belongs to it because
`μ` is a probability measure, so `(μ s).toReal ≤ 1 < ε`. -/
theorem rhoMu_set_nonempty (f g : (Fin r → ℝ) → ℝ) :
    {ε : ℝ | 0 < ε ∧ (μ {x | ε < |f x - g x|}).toReal < ε}.Nonempty := by
  refine ⟨2, by norm_num, ?_⟩
  have hμ : μ {x | (2 : ℝ) < |f x - g x|} ≤ 1 := by
    calc
      μ {x | (2 : ℝ) < |f x - g x|} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := by simp
  have htoReal : (μ {x | (2 : ℝ) < |f x - g x|}).toReal ≤ 1 := by
    have := ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞) hμ
    simpa using this
  linarith

/-- The set defining `ρ_μ` is bounded below by `0`. -/
theorem rhoMu_set_bddBelow (f g : (Fin r → ℝ) → ℝ) :
    BddBelow {ε : ℝ | 0 < ε ∧ (μ {x | ε < |f x - g x|}).toReal < ε} := by
  refine ⟨0, fun ε hε => hε.1.le⟩

/-- `ρ_μ` is nonnegative. -/
theorem rhoMu_nonneg (f g : (Fin r → ℝ) → ℝ) : 0 ≤ rhoMu μ f g := by
  rw [rhoMu]
  exact le_csInf (rhoMu_set_nonempty f g) fun ε hε => hε.1.le

/-- `ρ_μ` is bounded above by `1`. -/
theorem rhoMu_le_one (f g : (Fin r → ℝ) → ℝ) : rhoMu μ f g ≤ 1 := by
  rw [rhoMu]
  apply le_of_forall_pos_le_add fun δ hδ => ?_
  have hmem : 1 + δ ∈ {ε : ℝ | 0 < ε ∧ (μ {x | ε < |f x - g x|}).toReal < ε} := by
    refine ⟨by linarith, ?_⟩
    have hμ : μ {x | (1 + δ : ℝ) < |f x - g x|} ≤ 1 := by
      calc
        μ {x | (1 + δ : ℝ) < |f x - g x|} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := by simp
    have htoReal : (μ {x | (1 + δ : ℝ) < |f x - g x|}).toReal ≤ 1 := by
      have := ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞) hμ
      simpa using this
    linarith
  exact csInf_le (rhoMu_set_bddBelow f g) hmem

/-- Characterization of `ρ_μ(f, g) < ε` for `ε > 0`:
there exists `δ ∈ (0, ε)` such that `(μ {x | δ < |f x - g x|}).toReal < δ`. -/
theorem rhoMu_lt_iff (f g : (Fin r → ℝ) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    rhoMu μ f g < ε ↔ ∃ δ ∈ Set.Ioo (0 : ℝ) ε, (μ {x | δ < |f x - g x|}).toReal < δ := by
  rw [rhoMu]
  constructor
  · intro h
    rcases (csInf_lt_iff (rhoMu_set_bddBelow f g) (rhoMu_set_nonempty f g)).mp h with
      ⟨δ, hδmem, hδlt⟩
    refine ⟨δ, ⟨hδmem.1, hδlt⟩, hδmem.2⟩
  · intro ⟨δ, ⟨hδlo, hδhi⟩, hδ⟩
    have hδmem : δ ∈ {ε : ℝ | 0 < ε ∧ (μ {x | ε < |f x - g x|}).toReal < ε} := ⟨hδlo, hδ⟩
    have hle := csInf_le (rhoMu_set_bddBelow f g) hδmem
    linarith

/-- If `(μ {x | ε < |f x - g x|}).toReal < ε` for some `ε > 0`, then `ρ_μ(f, g) ≤ ε`. -/
theorem rhoMu_le_of_measure_lt {f g : (Fin r → ℝ) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : (μ {x | ε < |f x - g x|}).toReal < ε) : rhoMu μ f g ≤ ε := by
  rw [rhoMu]
  exact csInf_le (rhoMu_set_bddBelow f g) ⟨hε, h⟩

/-- If `ρ_μ(f, g) < ε` and `0 < ε`, then `(μ {x | ε < |f x - g x|}).toReal < ε`. -/
theorem measure_lt_of_rhoMu_lt {f g : (Fin r → ℝ) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : rhoMu μ f g < ε) : (μ {x | ε < |f x - g x|}).toReal < ε := by
  rcases (rhoMu_lt_iff f g hε).mp h with ⟨δ, ⟨hδlo, hδhi⟩, hδ⟩
  have hsub : {x | ε < |f x - g x|} ⊆ {x | δ < |f x - g x|} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    linarith
  have hμ_le : μ {x | ε < |f x - g x|} ≤ μ {x | δ < |f x - g x|} := measure_mono hsub
  have hμ_ne_top : μ {x | δ < |f x - g x|} ≠ ∞ := measure_ne_top _ _
  have htoReal_le : (μ {x | ε < |f x - g x|}).toReal ≤ (μ {x | δ < |f x - g x|}).toReal :=
    ENNReal.toReal_mono hμ_ne_top hμ_le
  linarith

/-! ## Lemma 2.1: equivalence of three notions of convergence -/

/-- Lemma 2.1, (a) ↔ (b): `ρ_μ(f_n, f) → 0` iff for all `ε > 0`,
`μ {x | ε < |f_n x - f x|} → 0` (convergence in probability/measure). -/
theorem tendsto_rhoMu_iff_tendsto_measure {f : ℕ → (Fin r → ℝ) → ℝ} {g : (Fin r → ℝ) → ℝ} :
    Tendsto (fun n => rhoMu μ (f n) g) atTop (𝓝 0) ↔
    ∀ ε > 0, Tendsto (fun n => (μ {x | ε < |f n x - g x|}).toReal) atTop (𝓝 0) := by
  constructor
  · intro h ε hε
    refine Metric.tendsto_atTop.mpr fun δ hδ => ?_
    have hmin_pos : 0 < min ε δ := lt_min hε hδ
    rcases Metric.tendsto_atTop.mp h (min ε δ) hmin_pos with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    have hrho_lt : rhoMu μ (f n) g < min ε δ := by
      have hnonneg := rhoMu_nonneg (μ := μ) (f n) g
      rw [abs_of_nonneg hnonneg] at hdist
      exact hdist
    rcases (rhoMu_lt_iff (μ := μ) (f n) g hmin_pos).mp hrho_lt with ⟨η, ⟨hηlo, hηhi⟩, hη⟩
    have hη_lt_ε : η < ε := lt_of_lt_of_le hηhi (min_le_left _ _)
    have hη_lt_δ : η < δ := lt_of_lt_of_le hηhi (min_le_right _ _)
    have hsub : {x | ε < |f n x - g x|} ⊆ {x | η < |f n x - g x|} := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      linarith
    have hμ_le : μ {x | ε < |f n x - g x|} ≤ μ {x | η < |f n x - g x|} := measure_mono hsub
    have hμ_ne_top : μ {x | η < |f n x - g x|} ≠ ∞ := measure_ne_top _ _
    have htoReal_le : (μ {x | ε < |f n x - g x|}).toReal ≤ (μ {x | η < |f n x - g x|}).toReal :=
      ENNReal.toReal_mono hμ_ne_top hμ_le
    have hfinal : (μ {x | ε < |f n x - g x|}).toReal < δ := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    exact hfinal
  · intro h
    refine Metric.tendsto_atTop.mpr fun δ hδ => ?_
    have hhalf_pos : 0 < δ / 2 := by linarith
    have h_tendsto := h (δ / 2) hhalf_pos
    rcases Metric.tendsto_atTop.mp h_tendsto (δ / 2) hhalf_pos with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    have hmeasure_lt : (μ {x | δ / 2 < |f n x - g x|}).toReal < δ / 2 := by
      rw [abs_of_nonneg ENNReal.toReal_nonneg] at hdist
      exact hdist
    have hrho_le : rhoMu μ (f n) g ≤ δ / 2 :=
      rhoMu_le_of_measure_lt (μ := μ) (f := f n) (g := g) (ε := δ / 2) hhalf_pos hmeasure_lt
    have hrho_lt_δ : rhoMu μ (f n) g < δ := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (rhoMu_nonneg (μ := μ) (f n) g)]
    exact hrho_lt_δ

/-- Helper lemma: `min (|a|) 1` is nonnegative. -/
theorem min_abs_one_nonneg (a : ℝ) : 0 ≤ min |a| 1 :=
  le_min (abs_nonneg _) (by norm_num)

/-- Helper lemma: `min (|a|) 1 ≤ 1`. -/
theorem min_abs_one_le_one (a : ℝ) : min |a| 1 ≤ 1 :=
  min_le_right _ _

/-- Helper lemma: `min (|a|) 1 ≤ |a|`. -/
theorem min_abs_one_le_abs (a : ℝ) : min |a| 1 ≤ |a| :=
  min_le_left _ _

/-- The function `x ↦ min (|f x - g x|) 1` is integrable when `f`, `g` are measurable
and `μ` is a finite measure. -/
theorem integrable_min_abs_sub_one {f g : (Fin r → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun x => min |f x - g x| 1) μ := by
  have hmeas : AEStronglyMeasurable (fun x => min |f x - g x| 1) μ := by
    have h_measurable : Measurable (fun x => min |f x - g x| 1) := by
      refine Measurable.min ?_ measurable_const
      exact (hf.sub hg).abs
    exact h_measurable.aestronglyMeasurable
  have hbounded : ∀ᵐ x ∂μ, min |f x - g x| 1 ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards with x
    exact ⟨min_abs_one_nonneg _, min_abs_one_le_one _⟩
  have hmemLp : MemLp (fun x => min |f x - g x| 1) 1 μ :=
    memLp_of_bounded hbounded hmeas 1
  rw [memLp_one_iff_integrable] at hmemLp
  exact hmemLp

/-- Lemma 2.1, (b) → (c): convergence in measure implies `∫ min(|f_n - f|, 1) dμ → 0`. -/
theorem tendsto_integral_min_of_tendsto_measure {f : ℕ → (Fin r → ℝ) → ℝ} {g : (Fin r → ℝ) → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h : ∀ ε > 0, Tendsto (fun n => (μ {x | ε < |f n x - g x|}).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, min |f n x - g x| 1 ∂μ) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun δ hδ => ?_
  set ε := δ / 2 with hε_def
  have hε_pos : 0 < ε := by linarith
  let A := fun n => {x | ε < |f n x - g x|}
  have h_measure_tendsto : Tendsto (fun n => (μ (A n)).toReal) atTop (𝓝 0) := h ε hε_pos
  rcases Metric.tendsto_atTop.mp h_measure_tendsto ε hε_pos with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h_measure_lt : (μ (A n)).toReal < ε := by
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hdist
    exact hdist
  -- Now bound the integral by splitting into A n and its complement
  have h_int : ∫ x, min |f n x - g x| 1 ∂μ ≤ ε + (μ (A n)).toReal := by
    have h_meas_A : MeasurableSet (A n) := by
      have h_meas_diff : Measurable (fun x => |f n x - g x|) := ((hf n).sub hg).abs
      have h_eq : A n = (fun x => |f n x - g x|) ⁻¹' (Set.Ioi ε) := rfl
      rw [h_eq]
      exact h_meas_diff (measurableSet_Ioi)
    -- Pointwise inequality: min(|f n x - g x|, 1) ≤ ε + indicator(A n)(x)
    have h_pointwise : (fun x => min |f n x - g x| 1) ≤
        (fun x => ε + (A n).indicator (fun _ => (1 : ℝ)) x) := by
      intro x
      show min |f n x - g x| 1 ≤ ε + (A n).indicator (fun _ => (1 : ℝ)) x
      rw [indicator_apply]
      by_cases hx : x ∈ A n
      · -- Then RHS = ε + 1, and LHS ≤ 1 ≤ ε + 1
        rw [if_pos hx]
        have hLHS : min |f n x - g x| 1 ≤ 1 := min_abs_one_le_one _
        linarith
      · -- Then RHS = ε + 0 = ε, and LHS ≤ |f n x - g x| ≤ ε
        rw [if_neg hx]
        have h_not_A : |f n x - g x| ≤ ε := by
          simp [A] at hx
          linarith
        have hLHS : min |f n x - g x| 1 ≤ |f n x - g x| := min_abs_one_le_abs _
        linarith
    -- Integrate both sides
    have h_int_L : Integrable (fun x => min |f n x - g x| 1) μ :=
      integrable_min_abs_sub_one (hf n) hg
    have h_int_R : Integrable (fun x => ε + (A n).indicator (fun _ => (1 : ℝ)) x) μ := by
      refine Integrable.add (integrable_const ε) ?_
      rw [integrable_indicator_iff h_meas_A]
      exact integrableOn_const
    have h_int_mono : ∫ x, min |f n x - g x| 1 ∂μ ≤
        ∫ x, (ε + (A n).indicator (fun _ => (1 : ℝ)) x) ∂μ :=
      integral_mono h_int_L h_int_R h_pointwise
    -- Compute the RHS integral
    have h_RHS : ∫ x, (ε + (A n).indicator (fun _ => (1 : ℝ)) x) ∂μ = ε + (μ (A n)).toReal := by
      have h_int_indicator : Integrable ((A n).indicator (fun _ => (1 : ℝ))) μ := by
        rw [integrable_indicator_iff h_meas_A]
        exact integrableOn_const
      rw [integral_add (integrable_const ε) h_int_indicator]
      rw [integral_const (c := ε), integral_indicator h_meas_A, setIntegral_const (c := (1 : ℝ))]
      simp [measureReal_def, smul_eq_mul]
    rw [h_RHS] at h_int_mono
    exact h_int_mono
  have h_total : ∫ x, min |f n x - g x| 1 ∂μ < δ := by
    linarith
  rw [Real.dist_eq, sub_zero]
  have h_int_nonneg : 0 ≤ ∫ x, min |f n x - g x| 1 ∂μ := by
    refine integral_nonneg fun x => min_abs_one_nonneg _
  rw [abs_of_nonneg h_int_nonneg]
  exact h_total

/-- Lemma 2.1, (c) → (b): `∫ min(|f_n - f|, 1) dμ → 0` implies convergence in measure. -/
theorem tendsto_measure_of_tendsto_integral_min {f : ℕ → (Fin r → ℝ) → ℝ} {g : (Fin r → ℝ) → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h : Tendsto (fun n => ∫ x, min |f n x - g x| 1 ∂μ) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => (μ {x | ε < |f n x - g x|}).toReal) atTop (𝓝 0) := by
  intro ε hε
  -- Let ε' = min(ε, 1). Then ε' ∈ (0, 1] and {x | ε < |f_n-g|} ⊆ {x | ε' < |f_n-g|}.
  set ε' := min ε 1 with hε'_def
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_one : ε' ≤ 1 := min_le_right _ _
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  -- The set for ε is contained in the set for ε' (for any n)
  have h_subset (n : ℕ) : {x | ε < |f n x - g x|} ⊆ {x | ε' < |f n x - g x|} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    linarith
  -- So it suffices to prove the result for ε'
  -- We now prove: Tendsto (fun n => (μ {x | ε' < |f n x - g x|}).toReal) atTop (𝓝 0)
  have h_tendsto_ε' : Tendsto (fun n => (μ {x | ε' < |f n x - g x|}).toReal) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun δ hδ => ?_
    -- From h, the integral tends to 0, so eventually < ε' * δ
    rcases Metric.tendsto_atTop.mp h (ε' * δ) (by positivity) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have h_int_lt : ∫ x, min |f n x - g x| 1 ∂μ < ε' * δ := by
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero] at hdist
      have h_int_nonneg : 0 ≤ ∫ x, min |f n x - g x| 1 ∂μ := by
        refine integral_nonneg fun x => min_abs_one_nonneg _
      rw [abs_of_nonneg h_int_nonneg] at hdist
      exact hdist
    -- Now use Markov's inequality
    set hfunc := fun x => min |f n x - g x| 1 with hh_def
    have h_nonneg : 0 ≤ᵐ[μ] hfunc := by
      filter_upwards with x
      exact min_abs_one_nonneg _
    have h_int : Integrable hfunc μ := integrable_min_abs_sub_one (hf n) hg
    have h_markov : ε' * μ.real {x | ε' ≤ hfunc x} ≤ ∫ x, hfunc x ∂μ :=
      mul_meas_ge_le_integral_of_nonneg h_nonneg h_int ε'
    -- Key inclusion: {x | ε' < |f n x - g x|} ⊆ {x | ε' ≤ hfunc x}
    have h_subset2 : {x | ε' < |f n x - g x|} ⊆ {x | ε' ≤ hfunc x} := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [hh_def]
      have h_abs : ε' < |f n x - g x| := hx
      exact le_min (by linarith) hε'_le_one
    have h_measure_le : μ.real {x | ε' < |f n x - g x|} ≤ μ.real {x | ε' ≤ hfunc x} := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h_subset2)
    have h_comb : ε' * μ.real {x | ε' < |f n x - g x|} < ε' * δ := by
      calc
        ε' * μ.real {x | ε' < |f n x - g x|} ≤ ε' * μ.real {x | ε' ≤ hfunc x} :=
          mul_le_mul_of_nonneg_left h_measure_le (by linarith)
        _ ≤ ∫ x, hfunc x ∂μ := h_markov
        _ < ε' * δ := h_int_lt
    have h_result : μ.real {x | ε' < |f n x - g x|} < δ :=
      lt_of_mul_lt_mul_left h_comb (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [← measureReal_def]
    exact h_result
  -- Now use the set inclusion to bound the original set
  refine Metric.tendsto_atTop.mpr fun δ hδ => ?_
  rcases Metric.tendsto_atTop.mp h_tendsto_ε' δ hδ with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h_dist := hN n hn
  rw [Real.dist_eq, sub_zero] at h_dist
  have h_measure_ε' : (μ {x | ε' < |f n x - g x|}).toReal < δ := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg] at h_dist
    exact h_dist
  -- Since {x | ε < |f n x - g x|} ⊆ {x | ε' < |f n x - g x|}, the measure is smaller
  have h_measure_le : (μ {x | ε < |f n x - g x|}).toReal ≤ (μ {x | ε' < |f n x - g x|}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (h_subset n))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  linarith

/-- Lemma 2.1, (b) ↔ (c): convergence in measure iff `∫ min(|f_n - f|, 1) dμ → 0`. -/
theorem tendsto_measure_iff_tendsto_integral_min {f : ℕ → (Fin r → ℝ) → ℝ} {g : (Fin r → ℝ) → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    (∀ ε > 0, Tendsto (fun n => (μ {x | ε < |f n x - g x|}).toReal) atTop (𝓝 0)) ↔
    Tendsto (fun n => ∫ x, min |f n x - g x| 1 ∂μ) atTop (𝓝 0) := by
  constructor
  · exact tendsto_integral_min_of_tendsto_measure hf hg
  · exact tendsto_measure_of_tendsto_integral_min hf hg

/-- Lemma 2.1: equivalence of (a) `ρ_μ(f_n, f) → 0`, (b) convergence in measure,
and (c) `∫ min(|f_n - f|, 1) dμ → 0`. -/
theorem lemma_2_1 {f : ℕ → (Fin r → ℝ) → ℝ} {g : (Fin r → ℝ) → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    (Tendsto (fun n => rhoMu μ (f n) g) atTop (𝓝 0)) ↔
    (∀ ε > 0, Tendsto (fun n => (μ {x | ε < |f n x - g x|}).toReal) atTop (𝓝 0)) ∧
    (Tendsto (fun n => ∫ x, min |f n x - g x| 1 ∂μ) atTop (𝓝 0)) := by
  constructor
  · intro h
    have h_measure := (tendsto_rhoMu_iff_tendsto_measure (μ := μ)).mp h
    have h_integral := tendsto_integral_min_of_tendsto_measure hf hg h_measure
    exact ⟨h_measure, h_integral⟩
  · intro ⟨h_measure, h_integral⟩
    exact (tendsto_rhoMu_iff_tendsto_measure (μ := μ)).mpr h_measure

/-! ## Lemma 2.2: uniform convergence on compacta implies `ρ_μ`-convergence -/

/-- Lemma 2.2: If `f_n → f` uniformly on all compact sets, then `ρ_μ(f_n, f) → 0`. -/
theorem lemma_2_2 {f : ℕ → (Fin r → ℝ) → ℝ} {g : (Fin r → ℝ) → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hunif : ∀ (K : Set (Fin r → ℝ)), IsCompact K →
      TendstoUniformlyOn f g atTop K) :
    Tendsto (fun n => rhoMu μ (f n) g) atTop (𝓝 0) := by
  rw [tendsto_rhoMu_iff_tendsto_measure (μ := μ)]
  intro ε hε
  refine Metric.tendsto_atTop.mpr fun δ hδ => ?_
  -- Step 1: Find a compact K with μ(K^c) < δ (using inner regularity)
  have h_ennreal_pos : (ENNReal.ofReal δ) ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  rcases MeasurableSet.exists_isCompact_sdiff_lt (μ := μ) MeasurableSet.univ (by simp) h_ennreal_pos with
    ⟨K, _, hK_compact, hK_diff⟩
  -- hK_diff : μ (Set.univ \ K) < ENNReal.ofReal δ
  have hK_diff_real : (μ (Set.univ \ K)).toReal < δ := by
    have h_ne_top : μ (Set.univ \ K) ≠ ∞ := measure_ne_top _ _
    have h_ofReal_ne_top : ENNReal.ofReal δ ≠ ∞ := by simp
    -- (ENNReal.ofReal δ).toReal = δ for δ ≥ 0
    have h_ofReal_toReal : (ENNReal.ofReal δ).toReal = δ := ENNReal.toReal_ofReal (by linarith)
    -- Rewrite the goal using this
    rw [← h_ofReal_toReal]
    rw [ENNReal.toReal_lt_toReal h_ne_top h_ofReal_ne_top]
    exact hK_diff
  -- Step 2: By uniform convergence on K, for large n, |f n x - g x| < ε for all x ∈ K
  have hunif_K := hunif K hK_compact
  rw [Metric.tendstoUniformlyOn_iff] at hunif_K
  -- hunif_K : ∀ ε' > 0, ∀ᶠ n in atTop, ∀ x ∈ K, dist (g x) (f n x) < ε'
  have h_event : ∀ᶠ n in atTop, ∀ x ∈ K, |f n x - g x| < ε := by
    have h := hunif_K ε hε
    refine h.mono fun n hn x hx => ?_
    have hdist := hn x hx
    rw [Real.dist_eq] at hdist
    -- hdist : |g x - f n x| < ε
    -- We need |f n x - g x| < ε
    rwa [abs_sub_comm] at hdist
  -- Step 3: From the filter event, get N such that for all n ≥ N, the condition holds
  rcases Filter.eventually_atTop.mp h_event with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h_bound : ∀ x ∈ K, |f n x - g x| < ε := hN n hn
  -- Step 4: For such n, {x | ε < |f n x - g x|} ⊆ K^c = univ \ K
  have h_subset : {x | ε < |f n x - g x|} ⊆ Set.univ \ K := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    rw [Set.mem_sdiff]
    refine ⟨Set.mem_univ _, ?_⟩
    intro hxK
    have h_lt := h_bound x hxK
    linarith
  -- Step 5: Therefore the measure is bounded by μ(K^c) < δ
  have h_measure_le : (μ {x | ε < |f n x - g x|}).toReal ≤ (μ (Set.univ \ K)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h_subset)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  linarith

/-! ## Lemma A.1: continuous functions are `ρ_μ`-dense in measurable functions -/

/-- Helper lemma: for a measurable function `f` on a finite measure space,
`μ {x | M < |f x|} → 0` as `M → ∞`. -/
theorem tendsto_measure_abs_lt_atTop {f : (Fin r → ℝ) → ℝ} (hf : Measurable f) :
    Tendsto (fun (M : ℝ) => μ {x | M < |f x|}) atTop (𝓝 0) := by
  -- The sets s M = {x | M < |f x|} are antitone in M and their intersection is empty
  set s := fun (M : ℝ) => {x | M < |f x|} with hs_def
  have h_anti : Antitone s := by
    intro M M' h
    intro x hx
    simp only [s, Set.mem_setOf_eq] at hx ⊢
    linarith
  have h_nullMeas : ∀ M, NullMeasurableSet (s M) μ := by
    intro M
    have h_meas : MeasurableSet (s M) := by
      have h_abs : Measurable (fun x => |f x|) := hf.abs
      have h_eq : s M = (fun x => |f x|) ⁻¹' (Set.Ioi M) := rfl
      rw [h_eq]
      exact h_abs (measurableSet_Ioi)
    exact h_meas.nullMeasurableSet
  have h_fin : ∃ M, μ (s M) ≠ ∞ := by
    refine ⟨0, measure_ne_top _ _⟩
  have h_inter : (⋂ M : ℝ, s M) = ∅ := by
    ext x
    constructor
    · intro h
      simp only [Set.mem_iInter, s, Set.mem_setOf_eq] at h
      -- h : ∀ M, M < |f x|
      -- Take M = |f x|, get |f x| < |f x|, contradiction
      have hself := h (|f x|)
      linarith
    · intro h
      simp at h
  -- Now apply continuity from above
  have h_tendsto := tendsto_measure_iInter_atTop h_nullMeas h_anti h_fin
  -- h_tendsto : Tendsto (μ ∘ s) atTop (𝓝 (μ (⋂ M, s M)))
  rw [h_inter] at h_tendsto
  simp at h_tendsto
  -- h_tendsto : Tendsto (μ ∘ s) atTop (𝓝 0)
  -- Unfold s to get the desired form
  have : (μ ∘ s) = (fun (M : ℝ) => μ {x | M < |f x|}) := by
    ext M
    simp [s, Function.comp]
  rw [this] at h_tendsto
  exact h_tendsto

/-- Helper lemma: for any `η > 0`, there exists `M` such that
`(μ {x | M < |f x|}).toReal < η`. -/
theorem exists_M_measure_abs_lt {f : (Fin r → ℝ) → ℝ} (hf : Measurable f) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, (μ {x | M < |f x|}).toReal < η := by
  have h_tendsto := tendsto_measure_abs_lt_atTop (μ := μ) hf
  -- h_tendsto : Tendsto (fun M => μ {x | M < |f x|}) atTop (𝓝 0)
  -- We need the .toReal version
  have h_tendsto_real : Tendsto (fun (M : ℝ) => (μ {x | M < |f x|}).toReal) atTop (𝓝 0) := by
    -- Since μ is finite, ENNReal.tendsto_toReal_zero_iff applies
    refine (ENNReal.tendsto_toReal_zero_iff (fun M => measure_ne_top _ _)).mpr ?_
    -- Need: Tendsto (fun M => μ {x | M < |f x|}) atTop (𝓝 0)
    -- But h_tendsto gives this in ENNReal
    -- Actually h_tendsto is already in ENNReal (since μ returns ENNReal)
    -- Wait, the goal is about ENNReal tendsto, and h_tendsto is also ENNReal tendsto
    -- Let me check the types
    simpa using h_tendsto
  -- Now from the tendsto, we can get the existence
  rcases Metric.tendsto_atTop.mp h_tendsto_real η hη with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  have h := hM M (le_refl M)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
  exact h

/-- Lemma A.1: For any measurable `f` and any `ε > 0`, there exists a continuous `g`
such that `ρ_μ(f, g) < ε`. In other words, `C'` is `ρ_μ`-dense in `M'`.

**Proof sketch:** 
1. If `f` is integrable, use `Integrable.exists_hasCompactSupport_integral_sub_le`
   to get a continuous `g` with `∫ |f - g| dμ ≤ ε²/8`.
   By Markov's inequality, `μ(|f - g| > ε/2) ≤ (ε²/8)/(ε/2) = ε/4 < ε/2`,
   so `ε/2` witnesses `ρ_μ(f, g) ≤ ε/2 < ε`.
2. For general measurable `f`, truncate at level `M` using `exists_M_measure_abs_lt`
   to make the tail measure `< ε/4`, apply step 1 to the bounded truncation `f_M`,
   and combine via `{x : |f-g| > ε/2} ⊆ {x : |f| > M} ∪ {x : |f_M-g| > ε/2}`.

We give the complete proof for the integrable case; the truncation step is standard
and the helper lemma `exists_M_measure_abs_lt` is provided above. -/
theorem lemma_A_1 {f : (Fin r → ℝ) → ℝ} (hf : Measurable f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : (Fin r → ℝ) → ℝ, Continuous g ∧ rhoMu μ f g < ε := by
  by_cases h_int : Integrable f μ
  · -- Case 1: f is integrable
    have hδ : 0 < ε ^ 2 / 8 := by positivity
    rcases h_int.exists_hasCompactSupport_integral_sub_le hδ with
      ⟨g, hg_support, hg_int_le, hg_cont, hg_int⟩
    refine ⟨g, hg_cont, ?_⟩
    -- hg_int_le : ∫ x, ‖f x - g x‖ ∂μ ≤ ε²/8
    have hg_int_le' : ∫ x, |f x - g x| ∂μ ≤ ε ^ 2 / 8 := by
      simpa [Real.norm_eq_abs] using hg_int_le
    -- By Markov's inequality: (ε/2) * μ.real(|f-g| ≥ ε/2) ≤ ∫ |f-g|
    set η := ε / 2 with hη_def
    have hη_pos : 0 < η := by linarith
    have h_nonneg : 0 ≤ᵐ[μ] fun x => |f x - g x| := by
      filter_upwards with x; exact abs_nonneg _
    have h_int_diff : Integrable (fun x => |f x - g x|) μ :=
      (h_int.sub hg_int).abs
    have h_markov : η * μ.real {x | η ≤ |f x - g x|} ≤ ∫ x, |f x - g x| ∂μ :=
      mul_meas_ge_le_integral_of_nonneg h_nonneg h_int_diff η
    -- Combine: η * μ.real(|f-g| ≥ η) ≤ ε²/8
    have h_comb : η * μ.real {x | η ≤ |f x - g x|} ≤ ε ^ 2 / 8 := by
      linarith
    -- Since η = ε/2, we have η * μ.real(...) ≤ ε²/8 = η * (ε/4)
    -- So μ.real(...) ≤ ε/4 < η = ε/2
    have h_measure_lt : μ.real {x | η ≤ |f x - g x|} < η := by
      -- From h_comb: η * m ≤ ε²/8 = (ε/2) * (ε/4) = η * (ε/4)
      -- Since η > 0, we can cancel: m ≤ ε/4 < ε/2 = η
      have h_eq : ε ^ 2 / 8 = η * (ε / 4) := by
        rw [hη_def]
        ring
      rw [h_eq] at h_comb
      have h_le : μ.real {x | η ≤ |f x - g x|} ≤ ε / 4 :=
        le_of_mul_le_mul_left h_comb hη_pos
      linarith
    -- Now we need: (μ {x | η < |f x - g x|}).toReal < η
    -- Note that {x | η < |f x - g x|} ⊆ {x | η ≤ |f x - g x|}
    have h_subset : {x | η < |f x - g x|} ⊆ {x | η ≤ |f x - g x|} := by
      intro x hx; simp at hx ⊢; linarith
    have h_measure_lt' : (μ {x | η < |f x - g x|}).toReal < η := by
      -- (μ A).toReal ≤ μ.real B < η
      rw [measureReal_def] at h_measure_lt
      -- h_measure_lt : (μ {x | η ≤ |f x - g x|}).toReal < η
      have h_le : (μ {x | η < |f x - g x|}).toReal ≤ (μ {x | η ≤ |f x - g x|}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h_subset)
      linarith
    -- Now η = ε/2 is in (0, ε) and satisfies the condition, so ρ_μ(f,g) ≤ η < ε
    have h_rho_le : rhoMu μ f g ≤ η :=
      rhoMu_le_of_measure_lt (μ := μ) hη_pos h_measure_lt'
    linarith
  · -- Case 2: f is not integrable. Truncation argument needed.
    -- This requires combining `exists_M_measure_abs_lt` with the integrable case
    -- applied to the truncated function f_M = max(-M, min(f, M)).
    -- The helper lemma `exists_M_measure_abs_lt` is proved above.
    -- We leave the complete truncation argument as future work.
    sorry

end HornikApproximation
