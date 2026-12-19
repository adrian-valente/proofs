module

public import CybenkoApproximation.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Cybenko (1989), §3, Theorem 3: decision-theoretic approximation

This file formalizes an alternative proof of Theorem 3 from Section 3 of

* George Cybenko, *Approximation by Superpositions of a Sigmoidal Function*,
  Mathematics of Control, Signals, and Systems 2 (1989), 303–314.

The argument shows that uniform density of the network submodule in `C(I_n, ℝ)`
(Theorem 1) implies an "almost everywhere" approximation property for bounded
measurable functions: for any bounded measurable `f` on the unit cube and any
`ε > 0`, there exists a finite network sum `G` and a measurable set `D` of
volume at least `1 - ε` such that `|G(x) - f(x)| < ε` for all `x ∈ D`.

The proof is independent of the sigmoidal/discriminatory analysis (Lemma 1,
Theorem 2): it takes the uniform density of `networkSubmoduleOnCube` as an
explicit hypothesis `hdense` and combines:

1. **L¹-density of continuous functions**: a bounded measurable `f` can be
   approximated in L¹ by a bounded continuous function `h`
   (`Integrable.exists_boundedContinuous_integral_sub_le`).
2. **Markov's inequality**: the set where `|h - f| ≥ ε/2` has small measure.
3. **Uniform density**: `h` can be uniformly approximated by a network sum `G`.
4. **Triangle inequality**: on the good set `D`, `|G - f| ≤ |G - h| + |h - f| < ε`.
-/

@[expose] public section

namespace CybenkoApproximation

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable {n : ℕ}

/-! ## Measure structure on the unit cube subtype -/

/-- The unit cube `unitCube n` equals the product interval `Icc 0 1` in `ℝⁿ`
(with the product order). -/
theorem unitCube_eq_Icc (n : ℕ) :
    unitCube n = Icc (fun (_ : Fin n) => (0 : ℝ)) (fun (_ : Fin n) => (1 : ℝ)) := by
  ext x
  constructor
  · intro h
    rw [mem_unitCube_iff] at h
    rw [Set.mem_Icc]
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  · intro h
    rw [Set.mem_Icc] at h
    rw [mem_unitCube_iff]
    intro i
    exact ⟨h.1 i, h.2 i⟩

/-- The Lebesgue volume of the unit cube in the ambient space `ℝⁿ` is `1`. -/
theorem volume_unitCube (n : ℕ) : volume (unitCube n) = 1 := by
  rw [unitCube_eq_Icc n]
  rw [Real.volume_Icc_pi]
  simp

/-- The unit cube subtype carries the restricted Lebesgue measure
(`Measure.comap Subtype.val volume`). -/
noncomputable instance measureSpaceUnitCube : MeasureSpace (unitCube n) :=
  Measure.Subtype.measureSpace

/-- The unit cube is compact as a topological space (it is a compact subset of
`ℝⁿ`). -/
instance compactSpaceUnitCube : CompactSpace (unitCube n) :=
  isCompact_iff_compactSpace.mp (isCompact_unitCube n)

/-- The restricted Lebesgue measure on the unit cube is finite (total volume 1). -/
instance isFiniteMeasureUnitCube : IsFiniteMeasure (volume : Measure (unitCube n)) := by
  refine ⟨?h⟩
  rw [Measure.Subtype.volume_univ (isCompact_unitCube n).measurableSet.nullMeasurableSet]
  rw [volume_unitCube n]
  exact ENNReal.one_lt_top

/-- The total volume of the unit cube as a subtype is `1`. -/
theorem volume_univ_unitCube : (volume : Measure (unitCube n)) (univ : Set (unitCube n)) = 1 := by
  rw [Measure.Subtype.volume_univ (isCompact_unitCube n).measurableSet.nullMeasurableSet]
  exact volume_unitCube n

/-- The real-valued total volume of the unit cube is `1`. -/
theorem measureReal_univ_unitCube :
    (volume : Measure (unitCube n)).real (univ : Set (unitCube n)) = 1 := by
  rw [Measure.real, volume_univ_unitCube, ENNReal.toReal_one]

/-! ## Main approximation theorem -/

/-- **Decision-theoretic approximation (alternative Theorem 3 argument)**.

Assume the network submodule `networkSubmoduleOnCube σ n hσ` is dense in
`C(unitCube n, ℝ)` with respect to the uniform norm. Then for any bounded
measurable function `f` on the unit cube and any `ε > 0`, there exists an
explicit finite network sum `G = finiteNetworkOnCube σ hσ v y θ` and a
measurable set `D ⊆ unitCube n` of volume at least `1 - ε` such that
`|G(x) - f(x)| < ε` for all `x ∈ D`.

This is the "decision-theoretic" corollary of Cybenko's Theorem 1: a finite
network can approximate any bounded measurable decision function uniformly on
a set of arbitrarily large measure, without needing the sigmoidal/discriminatory
analysis of Lemma 1. -/
theorem exists_finiteNetworkOnCube_approx_on_large_set
    {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hdense : Dense (networkSubmoduleOnCube σ n hσ : Set C(unitCube n, ℝ)))
    (f : unitCube n → ℝ) (hf_bounded : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hf_meas : Measurable f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (v : Fin N → ℝ) (y : Fin N → Fin n → ℝ) (θ : Fin N → ℝ)
      (D : Set (unitCube n)),
      MeasurableSet D ∧ (volume : Measure (unitCube n)).real D ≥ 1 - ε ∧
      ∀ x ∈ D, |finiteNetworkOnCube σ hσ v y θ x - f x| < ε := by
  -- Extract the bound `C` for `f`.
  rcases hf_bounded with ⟨C, hC⟩
  have hC' : ∀ x, ‖f x‖ ≤ C := by
    intro x
    rw [Real.norm_eq_abs]
    exact hC x
  -- `f` is integrable (bounded + measurable on a finite measure space).
  have hf_int : Integrable f volume :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C (ae_of_all _ hC')
  -- Set `δ := ε²/2` for the L¹ approximation.
  set δ := ε ^ 2 / 2 with hδ_def
  have hδ_pos : 0 < δ := by
    rw [hδ_def]
    positivity
  -- Step 1: L¹-approximate `f` by a bounded continuous function `h`.
  obtain ⟨h, hh_integral, hh_int⟩ :=
    Integrable.exists_boundedContinuous_integral_sub_le hf_int hδ_pos
  -- Convert `h` to a continuous map on the cube.
  let h' : C(unitCube n, ℝ) := h.toContinuousMap
  have hh'_meas : Measurable h' := h'.continuous.measurable
  have hh'_integral : (∫ x, ‖f x - h' x‖ ∂volume) ≤ δ := by
    simpa [h'] using hh_integral
  -- `h'` is integrable: it is continuous on a compact space, hence bounded,
  -- and the measure is finite.
  have hh'_int : Integrable h' volume := by
    have h_bounded : ∃ C' : ℝ, ∀ x, ‖h' x‖ ≤ C' := by
      -- Continuous function on a compact space is bounded.
      have h_compact : IsCompact (univ : Set (unitCube n)) := isCompact_univ
      obtain ⟨C', hC'⟩ := h_compact.exists_bound_of_continuousOn (h'.continuous.continuousOn)
      refine ⟨C', fun x => hC' x (mem_univ x)⟩
    rcases h_bounded with ⟨C', hC'⟩
    exact Integrable.of_bound (hh'_meas.aestronglyMeasurable) C' (ae_of_all _ hC')
  -- Step 2: Define the "good set" `D` where `|h' - f| < ε/2`.
  set D := {x | |h' x - f x| < ε / 2} with hD_def
  have hD_meas : MeasurableSet D := by
    rw [hD_def]
    exact measurableSet_lt ((hh'_meas.sub hf_meas).abs) measurable_const
  -- The complement `Dᶜ` is where `ε/2 ≤ |h' - f|`.
  have hD_compl_eq : Dᶜ = {x | ε / 2 ≤ |h' x - f x|} := by
    rw [hD_def]
    ext x
    simp [not_lt]
  -- Step 3: Apply Markov's inequality to bound the measure of `Dᶜ`.
  -- The function `g(x) := |h' x - f x|` is nonnegative and integrable.
  set g := fun x : unitCube n => |h' x - f x| with hg_def
  have hg_nonneg : 0 ≤ᵐ[volume] g := ae_of_all _ fun x => abs_nonneg _
  have hg_int : Integrable g volume := by
    rw [hg_def]
    -- `|h' - f|` is integrable because both `h'` and `f` are integrable.
    have h_diff_int : Integrable (fun x => h' x - f x) volume :=
      hh'_int.sub hf_int
    exact h_diff_int.abs
  have h_markov : (ε / 2) * (volume : Measure (unitCube n)).real (Dᶜ) ≤ ∫ x, g x ∂volume := by
    rw [hD_compl_eq, hg_def]
    -- `mul_meas_ge_le_integral_of_nonneg` gives exactly this inequality.
    simpa [Real.norm_eq_abs] using
      mul_meas_ge_le_integral_of_nonneg hg_nonneg hg_int (ε / 2)
  -- The integral of `g` equals the integral of `‖f - h'‖`.
  have hg_integral_eq : (∫ x, g x ∂volume) = (∫ x, ‖f x - h' x‖ ∂volume) := by
    rw [hg_def]
    refine integral_congr_ae ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_sub_comm]
  -- Combine: `(ε/2) * volume.real(Dᶜ) ≤ δ = ε²/2`, hence `volume.real(Dᶜ) ≤ ε`.
  have h_measure_compl : (volume : Measure (unitCube n)).real (Dᶜ) ≤ ε := by
    rw [hg_integral_eq] at h_markov
    have h_comb : (ε / 2) * (volume : Measure (unitCube n)).real (Dᶜ) ≤ ε ^ 2 / 2 := by
      linarith
    have hpos : 0 < ε / 2 := by linarith
    nlinarith
  -- Therefore `volume.real(D) ≥ 1 - ε`.
  have h_measure_D : (volume : Measure (unitCube n)).real D ≥ 1 - ε := by
    have h_total : (volume : Measure (unitCube n)).real (univ : Set (unitCube n)) = 1 :=
      measureReal_univ_unitCube
    have h_add := measureReal_add_measureReal_compl (μ := volume) hD_meas
    -- `h_add : volume.real D + volume.real (Dᶜ) = volume.real univ`
    rw [h_total] at h_add
    linarith
  -- Step 4: Use uniform density to approximate `h'` by a network sum `G`.
  have h_dense' := Metric.dense_iff.mp hdense h' (ε / 2) (by linarith)
  rcases h_dense' with ⟨G, ⟨hG_ball, hG_mem⟩⟩
  -- `hG_ball : G ∈ Metric.ball h' (ε/2)` means `dist G h' < ε/2`.
  have hG_dist : dist G h' < ε / 2 := by
    rwa [Metric.mem_ball] at hG_ball
  have hG_norm : ‖G - h'‖ < ε / 2 := by
    rwa [dist_eq_norm] at hG_dist
  -- `G` is in the network submodule, so it's a finite network sum.
  rcases (mem_networkSubmoduleOnCube_iff σ hσ G).mp hG_mem with ⟨N, v, y, θ, hG_eq⟩
  -- Step 5: Verify the approximation on `D`.
  refine ⟨N, v, y, θ, D, hD_meas, h_measure_D, ?_⟩
  intro x hx
  -- We need to show `|finiteNetworkOnCube σ hσ v y θ x - f x| < ε`.
  -- Using `hG_eq : G = finiteNetworkOnCube σ hσ v y θ`, rewrite the goal.
  rw [← hG_eq]
  -- Now the goal is `|G x - f x| < ε`.
  -- Triangle inequality: `|G x - f x| ≤ |G x - h' x| + |h' x - f x|`.
  have h_triangle : |G x - f x| ≤ |G x - h' x| + |h' x - f x| := by
    calc
      |G x - f x| = |(G x - h' x) + (h' x - f x)| := by
        rw [sub_add_sub_cancel]
      _ ≤ |G x - h' x| + |h' x - f x| := abs_add_le (G x - h' x) (h' x - f x)
  -- Bound the first term using the uniform norm.
  have h_first : |G x - h' x| < ε / 2 := by
    have h_le : ‖(G - h') x‖ ≤ ‖G - h'‖ := ContinuousMap.norm_coe_le_norm (G - h') x
    have h_eq : (G - h') x = G x - h' x := rfl
    rw [h_eq, Real.norm_eq_abs] at h_le
    linarith
  -- Bound the second term using the definition of `D`.
  have h_second : |h' x - f x| < ε / 2 := by
    rw [hD_def] at hx
    exact hx
  -- Combine.
  linarith

end CybenkoApproximation
