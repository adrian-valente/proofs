module

public import LeshnoNonpolynomial.Reduction

/-!
# Step 4: convolutions with smooth compactly supported profiles lie in the closure

This file formalizes Step 4 of the proof of Theorem 1 of

* M. Leshno, V. Ya. Lin, A. Pinkus, and S. Schocken,
  *Multilayer Feedforward Networks With a Nonpolynomial Activation Function
  Can Approximate Any Function*, Neural Networks 6 (1993), 861–867,

for **continuous** activations `σ`.  Step 4 states that for `φ ∈ C₀^∞`, the
convolution `σ * φ` lies in the closure `Σ̅₁`.  The paper's proof for general
`σ` in the class `M` (locally bounded, piecewise continuous) splits the
partition intervals into "good" and "bad" ones according to a small-measure
exceptional set `U`; for continuous `σ` no exceptional set is needed and the
Riemann-sum estimate goes through directly with uniform continuity of `σ` and
`φ` on compact sets, which is what we formalize here.

**Theorem** (`step4_convolution_continuous`): for continuous `σ`, `φ` and
`α ≥ 0`, the function `x ↦ ∫ y in (-α)..α, σ(x - y) * φ y` lies in the
uniform-on-compacta closure of `Σ₁(σ)`.  The proof approximates the integral
by the right-endpoint Riemann sum on the uniform partition of `[-α, α]` into
`m` subintervals; each summand `σ(x - yᵢ) * φ(yᵢ) * Δy` is a scalar multiple of
the generator `σ(1·x + (-yᵢ))`, hence lies in `Σ₁(σ)`, and the uniform
continuity of `σ` and `φ` on the relevant compact sets bounds the total error.

The general case `σ ∈ M` (with the small-measure exceptional set `U` of the
paper) is left as future work; see the project README.
-/

@[expose] public section

namespace LeshnoNonpolynomial

open Set Filter Polynomial MeasureTheory intervalIntegral
open scoped Topology ContDiff Interval

/-- **Step 4 (continuous case).** For continuous `σ`, `φ` and `α ≥ 0`, the
convolution integral `x ↦ ∫ y in (-α)..α, σ(x - y) * φ y` lies in the
uniform-on-compacta closure of `Σ₁(σ)`. -/
theorem step4_convolution_continuous {σ φ : ℝ → ℝ} (hσ : Continuous σ) (hφ : Continuous φ)
    {α : ℝ} (hα : 0 < α) :
    closureUC (networkSpan1 σ) (fun x => ∫ y in (-α)..α, σ (x - y) * φ y) := by
  intro K hK ε hε
  -- compact set containing all points x - y with x ∈ K, y ∈ [-α, α]
  let S : Set ℝ := (fun p : ℝ × ℝ => p.1 - p.2) '' (K ×ˢ Set.Icc (-α) α)
  have hS_compact : IsCompact S := (hK.prod isCompact_Icc).image (by fun_prop)
  have h_mem_S (x : ℝ) (hx : x ∈ K) {y : ℝ} (hy : y ∈ Set.Icc (-α) α) : x - y ∈ S :=
    ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have hσ_unif : UniformContinuousOn σ S :=
    hS_compact.uniformContinuousOn_of_continuous hσ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hσ_unif
  obtain ⟨Mσ, hMσ_nonneg, hMσ⟩ := IsCompact.exists_forall_abs_le hS_compact hσ
  have hφ_unif : UniformContinuousOn φ (Set.Icc (-α) α) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hφ_unif
  obtain ⟨Mφ, hMφ_nonneg, hMφ⟩ := IsCompact.exists_forall_abs_le isCompact_Icc hφ
  -- uniform-continuity tolerances, chosen so the total error is < ε
  set ησ := ε / (4 * (2 * α * Mφ + 1)) with hησ
  have hησ_pos : 0 < ησ := div_pos hε (by positivity)
  set ηφ := ε / (4 * (2 * α * Mσ + 1)) with hηφ
  have hηφ_pos : 0 < ηφ := div_pos hε (by positivity)
  rcases hσ_unif ησ hησ_pos with ⟨δσ, hδσ_pos, hδσ⟩
  rcases hφ_unif ηφ hηφ_pos with ⟨δφ, hδφ_pos, hδφ⟩
  -- choose the number of partition intervals m with mesh 2α/m < min δσ δφ
  have hmin_pos : 0 < min δσ δφ := lt_min hδσ_pos hδφ_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * α / min δσ δφ)
  have hm_pos : 0 < (m : ℝ) := by
    have hnonneg : 0 ≤ 2 * α / min δσ δφ := div_nonneg (by linarith) hmin_pos.le
    exact lt_of_le_of_lt hnonneg hm
  have hΔ : 2 * α / (m : ℝ) < min δσ δφ := by
    rw [div_lt_iff₀ hm_pos]
    have hm' := (div_lt_iff₀ hmin_pos).mp hm
    simpa [mul_comm] using hm'
  set Δy := 2 * α / (m : ℝ) with hΔy
  have hΔy_pos : 0 < Δy := div_pos (by linarith) hm_pos
  have hΔy_lt_δσ : Δy < δσ := lt_of_lt_of_le hΔ (min_le_left _ _)
  have hΔy_lt_δφ : Δy < δφ := lt_of_lt_of_le hΔ (min_le_right _ _)
  -- partition points a k = -α + k·Δy, k = 0, ..., m
  let a : ℕ → ℝ := fun k => -α + (k : ℝ) * Δy
  have ha_mono : Monotone a := by
    intro i j hij
    dsimp [a]
    gcongr
  have ha0 : a 0 = -α := by simp [a]
  have ham : a m = α := by
    dsimp [a]
    rw [hΔy]
    field_simp [ne_of_gt hm_pos]
    ring
  have halen (k : ℕ) : a (k + 1) - a k = Δy := by
    dsimp [a]
    push_cast
    ring
  -- the right-endpoint Riemann sum, as a function of x
  let R : ℝ → ℝ := fun x => ∑ k ∈ Finset.range m, σ (x - a (k + 1)) * φ (a (k + 1)) * Δy
  have hR_mem : R ∈ networkSpan1 σ := by
    have heq_sum : R = ∑ k ∈ Finset.range m,
        (fun x : ℝ => σ (x - a (k + 1)) * φ (a (k + 1)) * Δy) := by
      ext x
      simp [R, Finset.sum_apply]
    rw [heq_sum]
    apply Submodule.sum_mem
    intro k _
    have heq : (fun x : ℝ => σ (x - a (k + 1)) * φ (a (k + 1)) * Δy) =
        (φ (a (k + 1)) * Δy) • networkFun1 σ 1 (-a (k + 1)) := by
      ext x
      simp [networkFun1, Pi.smul_apply, smul_eq_mul]
      ring_nf
    rw [heq]
    exact Submodule.smul_mem _ _ (networkFun1_mem_networkSpan1 σ 1 (-a (k + 1)))
  refine ⟨R, hR_mem, fun x hx => ?_⟩
  let F : ℝ → ℝ := fun y => σ (x - y) * φ y
  have hF_cont : Continuous F := (hσ.comp (continuous_const.sub continuous_id)).mul hφ
  have hF_int (k : ℕ) : IntervalIntegrable F volume (a k) (a (k + 1)) :=
    hF_cont.intervalIntegrable _ _
  have hconv_split : (∫ y in (-α)..α, F y) = ∑ k ∈ Finset.range m, ∫ y in a k..a (k + 1), F y := by
    calc
      (∫ y in (-α)..α, F y) = (∫ y in a 0..a m, F y) := by rw [ha0, ham]
      _ = ∑ k ∈ Finset.range m, ∫ y in a k..a (k + 1), F y := by
        rw [intervalIntegral.sum_integral_adjacent_intervals (f := F) (a := a) (n := m)
          (fun k _ => hF_int k)]
  have h_per_interval (k : ℕ) (hk : k ∈ Finset.range m) :
      |σ (x - a (k + 1)) * φ (a (k + 1)) * Δy - ∫ y in a k..a (k + 1), F y| ≤
        Δy * (ησ * Mφ + Mσ * ηφ) := by
    have hk_lt : k < m := Finset.mem_range.mp hk
    set r := a (k + 1) with hr
    set C := σ (x - r) * φ r with hC
    have hr_mem_Icc : r ∈ Set.Icc (a k) (a (k + 1)) :=
      ⟨ha_mono (Nat.le_succ k), le_refl _⟩
    have hr_Icc : r ∈ Set.Icc (-α) α := by
      refine ⟨?_, ?_⟩
      · rw [← ha0]; exact ha_mono (Nat.zero_le _)
      · rw [← ham]; exact ha_mono (Nat.succ_le_of_lt hk_lt)
    have hC_int : (∫ _y in a k..a (k + 1), C) = C * Δy := by
      rw [intervalIntegral.integral_const, halen k, smul_eq_mul, mul_comm]
    have h_sub : (∫ y in a k..a (k + 1), F y) - C * Δy = ∫ y in a k..a (k + 1), (F y - C) := by
      rw [← hC_int, ← intervalIntegral.integral_sub (hF_int k) intervalIntegrable_const]
    have h_bound : ∀ y ∈ Ι (a k) (a (k + 1)), ‖F y - C‖ ≤ ησ * Mφ + Mσ * ηφ := by
      intro y hy
      have h_uIoc : Ι (a k) (a (k + 1)) = Set.Ioc (a k) (a (k + 1)) :=
        Set.uIoc_of_le (ha_mono (by omega : k ≤ k + 1))
      rw [h_uIoc] at hy
      have hy_Icc : y ∈ Set.Icc (-α) α := by
        refine ⟨?_, ?_⟩
        · rw [← ha0]; exact le_trans (ha_mono (Nat.zero_le _)) hy.1.le
        · rw [← ham]; exact le_trans hy.2 (ha_mono (Nat.succ_le_of_lt hk_lt))
      have hyr : |y - r| ≤ Δy := by
        rw [abs_le]
        have hlen := halen k
        constructor <;> linarith [hy.1, hy.2, hr_mem_Icc.1, hr_mem_Icc.2]
      have hxyS : x - y ∈ S := h_mem_S x hx hy_Icc
      have hxrS : x - r ∈ S := h_mem_S x hx hr_Icc
      have hσ_diff : |σ (x - y) - σ (x - r)| < ησ := by
        have hdist : dist (x - y) (x - r) < δσ := by
          rw [Real.dist_eq, show (x - y) - (x - r) = r - y by ring, abs_sub_comm]
          linarith
        have h := hδσ (x - y) hxyS (x - r) hxrS hdist
        rw [Real.dist_eq] at h
        exact h
      have hφ_diff : |φ y - φ r| < ηφ := by
        have hdist : dist y r < δφ := by
          rw [Real.dist_eq]
          linarith
        have h := hδφ y hy_Icc r hr_Icc hdist
        rw [Real.dist_eq] at h
        exact h
      rw [Real.norm_eq_abs]
      dsimp [F, C]
      calc
        |σ (x - y) * φ y - σ (x - r) * φ r| =
            |(σ (x - y) - σ (x - r)) * φ y + σ (x - r) * (φ y - φ r)| := by congr 1; ring
        _ ≤ |(σ (x - y) - σ (x - r)) * φ y| + |σ (x - r) * (φ y - φ r)| := abs_add_le _ _
        _ = |σ (x - y) - σ (x - r)| * |φ y| + |σ (x - r)| * |φ y - φ r| := by
          rw [abs_mul, abs_mul]
        _ ≤ ησ * Mφ + Mσ * ηφ := by
          have hprod1 : |σ (x - y) - σ (x - r)| * |φ y| ≤ ησ * Mφ :=
            mul_le_mul hσ_diff.le (hMφ y hy_Icc) (abs_nonneg _) hησ_pos.le
          have hprod2 : |σ (x - r)| * |φ y - φ r| ≤ Mσ * ηφ :=
            mul_le_mul (hMσ (x - r) hxrS) hφ_diff.le (abs_nonneg _) hMσ_nonneg
          linarith
    rw [abs_sub_comm, show σ (x - a (k + 1)) * φ (a (k + 1)) * Δy = C * Δy from rfl, h_sub]
    have h_norm := intervalIntegral.norm_integral_le_of_norm_le_const h_bound
    rw [Real.norm_eq_abs, halen k, abs_of_pos hΔy_pos] at h_norm
    simpa [mul_comm] using h_norm
  change |R x - (∫ y in (-α)..α, F y)| < ε
  rw [hconv_split]
  dsimp [R]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.range m,
        (σ (x - a (k + 1)) * φ (a (k + 1)) * Δy - ∫ y in a k..a (k + 1), F y)| ≤
        ∑ k ∈ Finset.range m,
          |σ (x - a (k + 1)) * φ (a (k + 1)) * Δy - ∫ y in a k..a (k + 1), F y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range m, Δy * (ησ * Mφ + Mσ * ηφ) :=
      Finset.sum_le_sum fun k hk => h_per_interval k hk
    _ = (m : ℝ) * (Δy * (ησ * Mφ + Mσ * ηφ)) := by simp
    _ = 2 * α * (ησ * Mφ + Mσ * ηφ) := by
      dsimp [Δy]
      field_simp [ne_of_gt hm_pos]
    _ < ε := by
      have hterm1 : 2 * α * (ησ * Mφ) < ε / 4 := by
        dsimp [ησ]
        rw [show 2 * α * ((ε / (4 * (2 * α * Mφ + 1))) * Mφ) =
          (2 * α * Mφ) * ε / (4 * (2 * α * Mφ + 1)) by ring]
        apply (div_lt_iff₀ (by positivity : 0 < 4 * (2 * α * Mφ + 1))).mpr
        nlinarith
      have hterm2 : 2 * α * (Mσ * ηφ) < ε / 4 := by
        dsimp [ηφ]
        rw [show 2 * α * (Mσ * (ε / (4 * (2 * α * Mσ + 1)))) =
          (2 * α * Mσ) * ε / (4 * (2 * α * Mσ + 1)) by ring]
        apply (div_lt_iff₀ (by positivity : 0 < 4 * (2 * α * Mσ + 1))).mpr
        nlinarith
      rw [mul_add]
      linarith

end LeshnoNonpolynomial
