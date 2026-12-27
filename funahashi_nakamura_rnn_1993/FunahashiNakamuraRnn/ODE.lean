import Mathlib
import FunahashiNakamuraRnn.Basic
import FunahashiNakamuraRnn.Approximation

/-!
# Funahashi & Nakamura (1993): ODE analysis tools

This file contains the ODE infrastructure for the proof of Theorem 3':

* `matrixAbsSum` — sum of absolute entries of a matrix, used as a substitute
  for the matrix operator norm (which is not readily available for sup-norm vectors);
* `norm_mulVec_le_matrixAbsSum` — bound on `‖W.mulVec v‖` in terms of `matrixAbsSum W`;
* `dist_le_of_approx_general` — Gronwall-style comparison lemma for two trajectories;
* `rnn_solution_a_priori_bound` — a priori bound for RNN solutions;
* `exists_rnn_solution_on_Icc` — local existence via Picard-Lindelöf;
* `exists_leaky_solution_on_Icc` — local existence for the leaky integrator.
-/

open Set Filter Metric
open scoped Topology NNReal

namespace FunahashiNakamuraRnn

variable {n : ℕ}

/-! ## Matrix absolute sum -/

/-- The sum of absolute values of all entries of a matrix.
Used as a substitute for the matrix operator norm when working with
sup-norm vectors `Fin n → ℝ`. -/
def matrixAbsSum {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, |W i j|

/-- `matrixAbsSum` is nonnegative. -/
theorem matrixAbsSum_nonneg {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixAbsSum W := by
  unfold matrixAbsSum
  refine Finset.sum_nonneg ?_
  intro i hi
  refine Finset.sum_nonneg ?_
  intro j hj
  exact abs_nonneg _

/-- Bound on `‖W.mulVec v‖` in terms of `matrixAbsSum W` and `‖v‖` (sup norm). -/
theorem norm_mulVec_le_matrixAbsSum {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖W.mulVec v‖ ≤ matrixAbsSum W * ‖v‖ := by
  have h_nonneg : 0 ≤ matrixAbsSum W * ‖v‖ :=
    mul_nonneg (matrixAbsSum_nonneg W) (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg h_nonneg).mpr ?_
  intro i
  rw [Matrix.mulVec_apply]
  -- ‖∑ j, W i j * v j‖ ≤ ∑ j, |W i j| * ‖v‖ ≤ matrixAbsSum W * ‖v‖
  calc
    ‖∑ j : Fin n, W i j * v j‖ ≤ ∑ j : Fin n, ‖W i j * v j‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, |W i j| * ‖v j‖ := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp [norm_mul]
    _ ≤ ∑ j : Fin n, |W i j| * ‖v‖ := by
      refine Finset.sum_le_sum ?_
      intro j hj
      gcongr
      exact norm_le_pi_norm v j
    _ = (∑ j : Fin n, |W i j|) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ matrixAbsSum W * ‖v‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      unfold matrixAbsSum
      -- Need: (∑ j, |W i j|) ≤ ∑ i', ∑ j, |W i' j|
      -- This is true because the RHS sums over all i', including i
      calc
        (∑ j : Fin n, |W i j|) = ∑ i' : Fin m, if i' = i then (∑ j : Fin n, |W i j|) else 0 := by
          simp
        _ ≤ ∑ i' : Fin m, ∑ j : Fin n, |W i' j| := by
          refine Finset.sum_le_sum ?_
          intro i' hi'
          by_cases h : i' = i
          · subst h; simp
          · simp [h]
            positivity

/-! ## Gronwall comparison lemma -/

/-- **Gronwall comparison lemma**: If two curves `x, y : ℝ → Fin n → ℝ` satisfy
`HasDerivAt x (f t (x t)) t` and `HasDerivAt y (g t (y t)) t` on `[0, T]`,
and the fields satisfy `‖f t (x t) - g t (y t)‖ ≤ L * ‖x t - y t‖ + δ`,
then `‖x t - y t‖ ≤ gronwallBound ‖x 0 - y 0‖ L δ t` for all `t ∈ [0, T]`.

Note: `gronwallBound δ₀ K ε t` = `δ₀ * exp(K*t) + (ε/K) * (exp(K*t) - 1)` for `K ≠ 0`,
where `δ₀` is the initial bound and `ε` is the additive term.

This is the workhorse lemma for Steps D1 and D2 of the paper. -/
theorem dist_le_of_approx_general {n : ℕ} {T L δ : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {x y : ℝ → Fin n → ℝ} {f g : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hx : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt x (f t (x t)) t)
    (hy : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt y (g t (y t)) t)
    (h_lip : ∀ t ∈ Icc (0 : ℝ) T, ‖f t (x t) - g t (y t)‖ ≤ L * ‖x t - y t‖ + δ) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖x t - y t‖ ≤ gronwallBound ‖x 0 - y 0‖ L δ t := by
  -- Define the difference curve d(t) = x(t) - y(t) and its derivative d'(t)
  set d := fun t : ℝ => x t - y t with hd_def
  set d' := fun t : ℝ => f t (x t) - g t (y t) with hd'_def
  have hd_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt d (d' t) t := by
    intro t ht
    rw [hd_def, hd'_def]
    exact ((hx t ht).sub (hy t ht))
  have hd_cont : ContinuousOn d (Icc (0 : ℝ) T) := by
    intro t ht
    exact (hd_deriv t ht).continuousAt.continuousWithinAt
  have h_deriv_within : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt d (d' t) (Ici t) t := by
    intro t ht
    have ht_mem : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
    exact (hd_deriv t ht_mem).hasDerivWithinAt
  have h_bound : ∀ t ∈ Ico (0 : ℝ) T, ‖d' t‖ ≤ L * ‖d t‖ + δ := by
    intro t ht
    have ht_mem : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
    rw [hd'_def, hd_def]
    exact h_lip t ht_mem
  have h_initial : ‖d 0‖ ≤ ‖x 0 - y 0‖ := by rw [hd_def]
  -- Apply the norm Gronwall inequality from mathlib
  -- norm_le_gronwallBound_of_norm_deriv_right_le gives:
  --   ‖d t‖ ≤ gronwallBound ‖d 0‖ L δ (t - 0)
  -- Since t - 0 = t and ‖d 0‖ = ‖x 0 - y 0‖, this is exactly what we need.
  have h_gronwall := norm_le_gronwallBound_of_norm_deriv_right_le
    hd_cont h_deriv_within h_initial h_bound
  intro t ht
  have h := h_gronwall t ht
  -- h : ‖d t‖ ≤ gronwallBound ‖d 0‖ L δ (t - 0)
  dsimp [d] at h
  -- Now h : ‖(fun t => x t - y t) t‖ ≤ gronwallBound ‖(fun t => x t - y t) 0‖ L δ (t - 0)
  simp at h
  -- h : ‖x t - y t‖ ≤ gronwallBound ‖x 0 - y 0‖ L δ t  (simp already simplified t-0 to t)
  exact h

/-! ## A priori bounds -/

/-- **A priori bound for RNN solutions**: If `u` is an RNN solution with
`σ` bounded in `[0,1]`, then each component satisfies
`|u i t| ≤ max (|u i 0|, τ * ∑ j, |W i j|)`. -/
theorem rnn_solution_a_priori_bound {τ : ℝ} (hτ_pos : 0 < τ)
    {W : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ → ℝ} (hσ : IsRnnSigmoid σ)
    {u : ℝ → Fin n → ℝ} (hu : IsRnnSolution τ W σ u) (t : ℝ) (i : Fin n) :
    |u t i| ≤ max (|u 0 i|) (τ * ∑ j : Fin n, |W i j|) := by
  sorry

/-! ## Local existence via Picard-Lindelöf -/

/-- **Local existence for RNN solutions** via Picard-Lindelöf.

Given `τ > 0`, a weight matrix `W`, an RNN sigmoid `σ`, an initial condition `u₀`,
and a time horizon `T` with `T < τ`, there exists a solution on `[0, T]`.

The condition `T < τ` is necessary because the Picard-Lindelöf time step
is capped by `τ` for this vector field.

The proof uses `IsPicardLindelof` on an extended interval `[-δ, T+δ]` where
`δ = (τ-T)/2`, then restricts to `[0,T]`. The extended interval ensures that
points in `[0,T]` are interior, giving `HasDerivAt` (not just `HasDerivWithinAt`).

TODO: Complete the Picard-Lindelof parameter computation. The key steps are:
1. Global Lipschitz constant: `K = τ⁻¹ + matrixAbsSum W * L_σ`
2. Norm bound on ball of radius `a`: `L = τ⁻¹*(‖u₀‖+a) + matrixAbsSum W`
3. Choose `a` large enough so that `L*(T+δ) ≤ a` (possible since `T+δ < τ`)
4. Apply `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt`
5. Convert to `HasDerivAt` using the extended interval trick -/
theorem exists_rnn_solution_on_Icc (τ : ℝ) (hτ_pos : 0 < τ)
    (W : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ → ℝ) (hσ : IsRnnSigmoid σ)
    (u₀ : Fin n → ℝ) (T : ℝ) (hT : 0 ≤ T) (hτ_gt_T : T < τ) :
    ∃ u : ℝ → Fin n → ℝ, u 0 = u₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt u (rnnVectorField τ W σ (u t)) t := by
  rcases hσ.lipschitz with ⟨L_σ, hL_σ⟩
  set δ := (τ - T) / 2 with hδ_def
  have hδ_pos : 0 < δ := by rw [hδ_def]; linarith
  set tmin := -δ with htmin_def
  set tmax := T + δ with htmax_def
  set Δ := T + δ with hΔ_def
  have hΔ_lt_τ : Δ < τ := by rw [hΔ_def, hδ_def]; linarith
  have h0_mem : (0 : ℝ) ∈ Icc tmin tmax := by
    rw [htmin_def, htmax_def, Set.mem_Icc]; constructor <;> linarith
  let t₀ : Icc tmin tmax := ⟨0, h0_mem⟩
  set S := matrixAbsSum W with hS_def
  have hS_nonneg : 0 ≤ S := matrixAbsSum_nonneg W
  have h_denom_pos : 0 < 1 - Δ / τ := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hΔ_lt_τ
  have h_denom_ne_zero : 1 - Δ / τ ≠ 0 := by linarith
  set a : ℝ := (S * Δ + ‖u₀‖ + 1) / (1 - Δ / τ) with ha_def
  have ha_pos : 0 < a := by
    rw [ha_def]; refine div_pos (by positivity) h_denom_pos
  have h_key_eq : a * (1 - Δ / τ) = S * Δ + ‖u₀‖ + 1 := by
    rw [ha_def]; field_simp [h_denom_ne_zero]
  set L : ℝ := a / τ + S with hL_def
  have hL_nonneg : 0 ≤ L := by rw [hL_def]; positivity
  have h_mul_max : L * Δ ≤ a - ‖u₀‖ := by
    rw [hL_def]
    have h_eq2 : a - ‖u₀‖ = (a / τ + S) * Δ + 1 := by
      field_simp [hτ_pos.ne.symm] at h_key_eq ⊢
      ring_nf at h_key_eq ⊢
      linarith
    linarith
  have ha_ge_norm : ‖u₀‖ ≤ a := by
    have h_nonneg : 0 ≤ L * Δ := mul_nonneg hL_nonneg (by
      rw [hΔ_def]; positivity)
    linarith
  let a_nn : ℝ≥0 := ⟨a, ha_pos.le⟩
  let r_nn : ℝ≥0 := ⟨‖u₀‖, norm_nonneg _⟩
  let L_nn : ℝ≥0 := ⟨L, hL_nonneg⟩
  -- Coercion lemmas for the let bindings
  have ha_coe : (a_nn : ℝ) = a := rfl
  have hr_coe : (r_nn : ℝ) = ‖u₀‖ := rfl
  have hL_coe' : (L_nn : ℝ) = L := rfl
  set K : ℝ≥0 := ⟨τ⁻¹ + S * (L_σ : ℝ), by
    have h1 : 0 ≤ τ⁻¹ := by positivity
    have h2 : 0 ≤ S * (L_σ : ℝ) := mul_nonneg hS_nonneg (by exact mod_cast L_σ.2)
    positivity⟩
  have h_picard : IsPicardLindelof (fun (_ : ℝ) => rnnVectorField τ W σ) t₀ (0 : Fin n → ℝ)
      a_nn r_nn L_nn K := by
    apply IsPicardLindelof.of_time_independent
    · -- hb: ∀ x ∈ closedBall (0 : Fin n → ℝ) a_nn, ‖rnnVectorField τ W σ x‖ ≤ L_nn
      intro x hx
      have hx_norm : ‖x‖ ≤ a := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        -- hx : ‖x - 0‖ ≤ (a_nn : ℝ)
        -- Use the coercion lemma
        simpa [ha_coe, sub_zero] using hx
      -- Goal: ‖rnnVectorField τ W σ x‖ ≤ (L_nn : ℝ)
      rw [hL_coe']
      -- Goal: ‖rnnVectorField τ W σ x‖ ≤ L = a/τ + S
      rw [hL_def]
      unfold rnnVectorField
      refine le_trans (norm_add_le _ _) ?_
      have h1 : ‖(-(τ⁻¹)) • x‖ ≤ a / τ := by
        rw [norm_smul]
        have h_norm_neg : ‖(-(τ⁻¹) : ℝ)‖ = τ⁻¹ := by
          rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
        rw [h_norm_neg]
        rw [div_eq_mul_inv, mul_comm a τ⁻¹]
        gcongr
      have h2 : ‖W.mulVec (σ ∘ x)‖ ≤ S := by
        refine le_trans (norm_mulVec_le_matrixAbsSum W (σ ∘ x)) ?_
        rw [hS_def]
        have h_sigma_norm : ‖σ ∘ x‖ ≤ 1 := by
          refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_
          intro i
          simp [Function.comp_apply]
          have h_lo := hσ.zero_le (x i)
          have h_hi := hσ.le_one (x i)
          rw [abs_le]
          constructor
          · linarith
          · exact h_hi
        have := mul_le_mul_of_nonneg_left h_sigma_norm (matrixAbsSum_nonneg W)
        simpa [mul_one] using this
      gcongr
    · -- hl: LipschitzOnWith K (rnnVectorField τ W σ) (closedBall (0 : Fin n → ℝ) a_nn)
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro u hu v hv
      have hu_norm : ‖u‖ ≤ a := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hu
        simpa [ha_coe, sub_zero] using hu
      have hv_norm : ‖v‖ ≤ a := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hv
        simpa [ha_coe, sub_zero] using hv
      rw [dist_eq_norm, dist_eq_norm]
      unfold rnnVectorField
      have h_sub : (-(τ⁻¹) • u + W.mulVec (σ ∘ u)) - (-(τ⁻¹) • v + W.mulVec (σ ∘ v)) =
          (-(τ⁻¹)) • (u - v) + W.mulVec ((σ ∘ u) - (σ ∘ v)) := by
        simp [sub_smul, add_sub_add_comm, Matrix.mulVec_sub, Pi.sub_apply, smul_sub]
      rw [h_sub]
      refine le_trans (norm_add_le _ _) ?_
      have h1 : ‖(-(τ⁻¹)) • (u - v)‖ = τ⁻¹ * ‖u - v‖ := by
        rw [norm_smul]
        have h_norm_neg : ‖(-(τ⁻¹) : ℝ)‖ = τ⁻¹ := by
          rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
        rw [h_norm_neg]
      have h2 : ‖W.mulVec ((σ ∘ u) - (σ ∘ v))‖ ≤ S * ‖(σ ∘ u) - (σ ∘ v)‖ :=
        norm_mulVec_le_matrixAbsSum W ((σ ∘ u) - (σ ∘ v))
      have h3 : ‖(σ ∘ u) - (σ ∘ v)‖ ≤ (L_σ : ℝ) * ‖u - v‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
        intro i
        simp [Function.comp_apply, Pi.sub_apply]
        have h_dist := hL_σ.dist_le_mul (u i) (v i)
        rw [Real.dist_eq] at h_dist
        have h_norm_le : |u i - v i| ≤ ‖u - v‖ := by
          have := norm_le_pi_norm (u - v) i
          simp [Pi.sub_apply] at this
          exact this
        have hLσ_nonneg : 0 ≤ (L_σ : ℝ) := by exact mod_cast L_σ.2
        have h_abs : |σ (u i) - σ (v i)| ≤ (L_σ : ℝ) * |u i - v i| := h_dist
        -- Combine: |σ(u i) - σ(v i)| ≤ L_σ * |u i - v i| ≤ L_σ * ‖u - v‖
        apply le_trans h_abs
        gcongr
      rw [h1]
      have hK_coe : (K : ℝ) = τ⁻¹ + S * (L_σ : ℝ) := rfl
      rw [hK_coe]
      ring_nf
      gcongr
      have hS_nonneg' : 0 ≤ S := hS_nonneg
      nlinarith
    · -- hm: L_nn * max (tmax - t₀) (t₀ - tmin) ≤ a_nn - r_nn
      have h_max_eq : max (tmax - t₀.val) (t₀.val - tmin) = Δ := by
        -- t₀.val = 0 by definition
        have ht₀_val : t₀.val = (0 : ℝ) := rfl
        rw [ht₀_val, htmax_def, htmin_def, hΔ_def]
        -- Goal: max (T + δ - 0) (0 - (-δ)) = T + δ
        -- = max (T + δ) δ = T + δ (since T ≥ 0, δ > 0)
        have h_le : δ ≤ T + δ := by linarith
        simp [h_le]
      rw [h_max_eq]
      -- Goal: L_nn * Δ ≤ a_nn - r_nn
      -- L_nn * Δ is ℝ (via SMul), a_nn - r_nn is NNReal (coerced to ℝ)
      -- Use the coercion lemmas
      have h_le_nn : r_nn ≤ a_nn := by
        rw [← NNReal.coe_le_coe, hr_coe, ha_coe]
        exact ha_ge_norm
      -- Now the goal is definitionally: (L_nn : ℝ) * Δ ≤ ((a_nn - r_nn : ℝ≥0) : ℝ)
      -- Using NNReal.coe_sub h_le_nn, the RHS becomes (a_nn : ℝ) - (r_nn : ℝ) = a - ‖u₀‖
      -- And (L_nn : ℝ) = L
      -- So the goal becomes: L * Δ ≤ a - ‖u₀‖, which is h_mul_max
      simpa [NNReal.coe_sub h_le_nn, ha_coe, hr_coe, hL_coe'] using h_mul_max
  have h_initial_mem : u₀ ∈ closedBall (0 : Fin n → ℝ) r_nn := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp [r_nn, hr_coe]
  rcases h_picard.exists_eq_forall_mem_Icc_hasDerivWithinAt h_initial_mem with ⟨u, hu0, hu_deriv⟩
  refine ⟨u, ?_, ?_⟩
  · simpa using hu0
  · intro t ht
    have ht_mem : t ∈ Icc tmin tmax := by
      rw [htmin_def, htmax_def, Set.mem_Icc]
      rcases ht with ⟨ht0, htT⟩
      constructor <;> linarith
    have h_within := hu_deriv t ht_mem
    have h_nhds : Icc tmin tmax ∈ nhds t := by
      rw [mem_nhds_iff_exists_Ioo_subset]
      refine ⟨tmin, tmax, ?_, Set.Ioo_subset_Icc_self⟩
      rw [htmin_def, htmax_def, Set.mem_Ioo]
      rcases ht with ⟨ht0, htT⟩
      constructor <;> linarith
    exact h_within.hasDerivAt h_nhds

set_option maxHeartbeats 800000 in
/-- **Local existence for leaky integrator solutions** via Picard-Lindelöf.

Same pattern as `exists_rnn_solution_on_Icc` but for the leaky integrator field.

Note: S membership is NOT part of the conclusion. The original statement claiming
S membership for arbitrary compact convex S is mathematically false (counterexample:
S = {x₀}). S membership is handled separately in Theorems.lean via a bootstrap argument. -/
theorem exists_leaky_solution_on_Icc {N : ℕ} (τ : ℝ) (hτ_pos : 0 < τ)
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin N) (Fin n) ℝ) (θ : Fin N → ℝ)
    (σ : ℝ → ℝ) (hσ : IsRnnSigmoid σ) (x₀ : Fin n → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hτ_gt_T : T < τ) :
    ∃ x_bar : ℝ → Fin n → ℝ, x_bar 0 = x₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt x_bar (leakyIntegratorField τ A B θ σ (x_bar t)) t := by
  rcases hσ.lipschitz with ⟨L_σ, hL_σ⟩
  set δ := (τ - T) / 2 with hδ_def
  have hδ_pos : 0 < δ := by rw [hδ_def]; linarith
  set tmin := -δ with htmin_def
  set tmax := T + δ with htmax_def
  set Δ := T + δ with hΔ_def
  have hΔ_lt_τ : Δ < τ := by rw [hΔ_def, hδ_def]; linarith
  have h0_mem : (0 : ℝ) ∈ Icc tmin tmax := by
    rw [htmin_def, htmax_def, Set.mem_Icc]
    constructor <;> linarith
  let t₀ : Icc tmin tmax := ⟨0, h0_mem⟩
  set S := matrixAbsSum A with hS_def
  set SB := matrixAbsSum B with hSB_def
  have hS_nonneg : 0 ≤ S := matrixAbsSum_nonneg A
  have hSB_nonneg : 0 ≤ SB := matrixAbsSum_nonneg B
  have h_denom_pos : 0 < 1 - Δ / τ := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hΔ_lt_τ
  have h_denom_ne_zero : 1 - Δ / τ ≠ 0 := by linarith
  set a : ℝ := (S * Δ + ‖x₀‖ + 1) / (1 - Δ / τ) with ha_def
  have ha_pos : 0 < a := by
    rw [ha_def]
    exact div_pos (by positivity) h_denom_pos
  have h_key_eq : a * (1 - Δ / τ) = S * Δ + ‖x₀‖ + 1 := by
    rw [ha_def]
    field_simp [h_denom_ne_zero]
  set L : ℝ := a / τ + S with hL_def
  have hL_nonneg : 0 ≤ L := by rw [hL_def]; positivity
  have h_mul_max : L * Δ ≤ a - ‖x₀‖ := by
    rw [hL_def]
    have h_eq2 : a - ‖x₀‖ = (a / τ + S) * Δ + 1 := by
      field_simp [hτ_pos.ne.symm] at h_key_eq ⊢
      ring_nf at h_key_eq ⊢
      linarith
    linarith
  have ha_ge_norm : ‖x₀‖ ≤ a := by
    have h_nonneg : 0 ≤ L * Δ := mul_nonneg hL_nonneg (by rw [hΔ_def]; positivity)
    linarith
  let a_nn : ℝ≥0 := ⟨a, ha_pos.le⟩
  let r_nn : ℝ≥0 := ⟨‖x₀‖, norm_nonneg _⟩
  let L_nn : ℝ≥0 := ⟨L, hL_nonneg⟩
  have ha_coe : (a_nn : ℝ) = a := rfl
  have hr_coe : (r_nn : ℝ) = ‖x₀‖ := rfl
  have hL_coe' : (L_nn : ℝ) = L := rfl
  set K : ℝ≥0 := ⟨τ⁻¹ + S * SB * (L_σ : ℝ), by
    have h1 : 0 ≤ τ⁻¹ := by positivity
    have h2 : 0 ≤ S * SB * (L_σ : ℝ) :=
      mul_nonneg (mul_nonneg hS_nonneg hSB_nonneg) (by exact mod_cast L_σ.2)
    positivity⟩
  have h_picard : IsPicardLindelof (fun (_ : ℝ) => leakyIntegratorField τ A B θ σ)
      t₀ (0 : Fin n → ℝ) a_nn r_nn L_nn K := by
    apply IsPicardLindelof.of_time_independent
    · intro x hx
      have hx_norm : ‖x‖ ≤ a := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        simpa [ha_coe, sub_zero] using hx
      rw [hL_coe', hL_def]
      unfold leakyIntegratorField feedforwardVectorField
      refine le_trans (norm_add_le _ _) ?_
      have h1 : ‖(-(τ⁻¹)) • x‖ ≤ a / τ := by
        rw [norm_smul]
        have h_norm_neg : ‖(-(τ⁻¹) : ℝ)‖ = τ⁻¹ := by
          rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
        rw [h_norm_neg, div_eq_mul_inv, mul_comm a τ⁻¹]
        gcongr
      have h2 : ‖A.mulVec (σ ∘ (B.mulVec x + θ))‖ ≤ S := by
        refine le_trans (norm_mulVec_le_matrixAbsSum A (σ ∘ (B.mulVec x + θ))) ?_
        rw [hS_def]
        have h_sigma_norm : ‖σ ∘ (B.mulVec x + θ)‖ ≤ 1 := by
          refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_
          intro i
          simp only [Function.comp_apply, Pi.add_apply, Real.norm_eq_abs]
          rw [abs_le]
          constructor
          · linarith [hσ.zero_le (B.mulVec x i + θ i)]
          · exact hσ.le_one (B.mulVec x i + θ i)
        have h := mul_le_mul_of_nonneg_left h_sigma_norm (matrixAbsSum_nonneg A)
        simpa [mul_one] using h
      gcongr
    · rw [lipschitzOnWith_iff_dist_le_mul]
      intro u hu v hv
      rw [dist_eq_norm, dist_eq_norm]
      unfold leakyIntegratorField feedforwardVectorField
      have h_sub : (-(τ⁻¹) • u + A.mulVec (σ ∘ (B.mulVec u + θ))) -
          (-(τ⁻¹) • v + A.mulVec (σ ∘ (B.mulVec v + θ))) =
          (-(τ⁻¹)) • (u - v) +
            A.mulVec ((σ ∘ (B.mulVec u + θ)) - (σ ∘ (B.mulVec v + θ))) := by
        simp [add_sub_add_comm, Matrix.mulVec_sub, smul_sub]
      rw [h_sub]
      refine le_trans (norm_add_le _ _) ?_
      have h1 : ‖(-(τ⁻¹)) • (u - v)‖ = τ⁻¹ * ‖u - v‖ := by
        rw [norm_smul]
        have h_norm_neg : ‖(-(τ⁻¹) : ℝ)‖ = τ⁻¹ := by
          rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
        rw [h_norm_neg]
      have h2 : ‖A.mulVec ((σ ∘ (B.mulVec u + θ)) - (σ ∘ (B.mulVec v + θ)))‖ ≤
          S * ‖(σ ∘ (B.mulVec u + θ)) - (σ ∘ (B.mulVec v + θ))‖ := by
        simpa only [hS_def] using
          norm_mulVec_le_matrixAbsSum A
            ((σ ∘ (B.mulVec u + θ)) - (σ ∘ (B.mulVec v + θ)))
      have h3a : ‖(σ ∘ (B.mulVec u + θ)) - (σ ∘ (B.mulVec v + θ))‖ ≤
          (L_σ : ℝ) * ‖(B.mulVec u + θ) - (B.mulVec v + θ)‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
        intro i
        simp only [Pi.sub_apply, Function.comp_apply, Real.norm_eq_abs]
        have h_dist := hL_σ.dist_le_mul ((B.mulVec u + θ) i) ((B.mulVec v + θ) i)
        rw [Real.dist_eq] at h_dist
        have h_norm_le : |(B.mulVec u + θ) i - (B.mulVec v + θ) i| ≤
            ‖(B.mulVec u + θ) - (B.mulVec v + θ)‖ := by
          have h := norm_le_pi_norm ((B.mulVec u + θ) - (B.mulVec v + θ)) i
          simp only [Pi.sub_apply] at h
          exact h
        apply le_trans h_dist
        exact mul_le_mul_of_nonneg_left h_norm_le (by exact mod_cast L_σ.2)
      have h_input_sub : (B.mulVec u + θ) - (B.mulVec v + θ) = B.mulVec (u - v) := by
        rw [Matrix.mulVec_sub]
        abel
      have h4 : ‖(B.mulVec u + θ) - (B.mulVec v + θ)‖ ≤ SB * ‖u - v‖ := by
        rw [h_input_sub, hSB_def]
        exact norm_mulVec_le_matrixAbsSum B (u - v)
      have h3 : ‖(σ ∘ (B.mulVec u + θ)) - (σ ∘ (B.mulVec v + θ))‖ ≤
          (L_σ : ℝ) * (SB * ‖u - v‖) :=
        le_trans h3a (mul_le_mul_of_nonneg_left h4 (by exact mod_cast L_σ.2))
      rw [h1]
      have hK_coe : (K : ℝ) = τ⁻¹ + S * SB * (L_σ : ℝ) := rfl
      rw [hK_coe]
      calc
        τ⁻¹ * ‖u - v‖ +
            ‖A.mulVec ((σ ∘ (B.mulVec u + θ)) - (σ ∘ (B.mulVec v + θ)))‖ ≤
            τ⁻¹ * ‖u - v‖ +
              S * ‖(σ ∘ (B.mulVec u + θ)) - (σ ∘ (B.mulVec v + θ))‖ :=
          add_le_add (le_refl _) h2
        _ ≤ τ⁻¹ * ‖u - v‖ + S * ((L_σ : ℝ) * (SB * ‖u - v‖)) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h3 hS_nonneg)
        _ = (τ⁻¹ + S * SB * (L_σ : ℝ)) * ‖u - v‖ := by ring
    · have h_max_eq : max (tmax - t₀.val) (t₀.val - tmin) = Δ := by
        have ht₀_val : t₀.val = (0 : ℝ) := rfl
        rw [ht₀_val, htmax_def, htmin_def, hΔ_def]
        have h_le : δ ≤ T + δ := by linarith
        simp [h_le]
      rw [h_max_eq]
      have h_le_nn : r_nn ≤ a_nn := by
        rw [← NNReal.coe_le_coe, hr_coe, ha_coe]
        exact ha_ge_norm
      simpa [NNReal.coe_sub h_le_nn, ha_coe, hr_coe, hL_coe'] using h_mul_max
  have h_initial_mem : x₀ ∈ closedBall (0 : Fin n → ℝ) r_nn := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp [r_nn, hr_coe]
  rcases h_picard.exists_eq_forall_mem_Icc_hasDerivWithinAt h_initial_mem with
    ⟨x_bar, hx_bar0, hx_bar_deriv⟩
  refine ⟨x_bar, ?_, ?_⟩
  · simpa using hx_bar0
  · intro t ht
    have ht_mem : t ∈ Icc tmin tmax := by
      rw [htmin_def, htmax_def, Set.mem_Icc]
      rcases ht with ⟨ht0, htT⟩
      constructor <;> linarith
    have h_within := hx_bar_deriv t ht_mem
    have h_nhds : Icc tmin tmax ∈ nhds t := by
      rw [mem_nhds_iff_exists_Ioo_subset]
      refine ⟨tmin, tmax, ?_, Set.Ioo_subset_Icc_self⟩
      rw [htmin_def, htmax_def, Set.mem_Ioo]
      rcases ht with ⟨ht0, htT⟩
      constructor <;> linarith
    exact h_within.hasDerivAt h_nhds

/-- **A priori bound for leaky integrator solutions**. -/
theorem leaky_a_priori_bound {N : ℕ} {τ : ℝ} (hτ_pos : 0 < τ)
    {A : Matrix (Fin n) (Fin N) ℝ} {B : Matrix (Fin N) (Fin n) ℝ} {θ : Fin N → ℝ}
    {σ : ℝ → ℝ} (hσ : IsRnnSigmoid σ)
    {x_bar : ℝ → Fin n → ℝ}
    (hx_bar : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt x_bar (leakyIntegratorField τ A B θ σ (x_bar t)) t)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (i : Fin n) :
    |x_bar t i| ≤ max (|x_bar 0 i|) (τ * ∑ j : Fin N, |A i j|) := by
  sorry

/-- **Global existence for RNN solutions** (not used in the main proof).
Left as `sorry` — the finite-time existence `exists_rnn_solution_on_Icc`
is sufficient for Theorem 3'. -/
theorem rnn_global_existence (τ : ℝ) (hτ_pos : 0 < τ)
    (W : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ → ℝ) (hσ : IsRnnSigmoid σ)
    (u₀ : Fin n → ℝ) :
    ∃ u : ℝ → Fin n → ℝ, IsRnnSolution τ W σ u ∧ u 0 = u₀ := by
  sorry

end FunahashiNakamuraRnn
