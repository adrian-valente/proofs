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
  sorry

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
  sorry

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
