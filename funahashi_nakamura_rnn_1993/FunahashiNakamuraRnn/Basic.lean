import Mathlib
import HornikApproximation.Basic

/-!
# Funahashi & Nakamura (1993), "Approximation of dynamical systems by continuous time
recurrent neural networks": basic definitions

This file formalizes the basic objects of

* Kazuyuki Funahashi and Yuichi Nakamura,
  *Approximation of dynamical systems by continuous time recurrent neural networks*,
  Neural Networks 6(6) (1993), 801–806.

We represent vectors in `ℝⁿ` as functions `Fin n → ℝ` with the sup norm (L∞),
matching the Cybenko and Hornik formalizations in this repository.

The main definitions are:

* `IsRnnSigmoid` — a sigmoid activation suitable for continuous-time RNNs
  (squashing + C¹ + bounded derivative);
* `rnnVectorField` — the vector field of a continuous-time RNN
  `du/dt = -(1/τ)u + W·σ(u)`;
* `IsRnnSolution` — the predicate that a curve is a solution of the RNN;
* `rnnOutput` — projection from an augmented state space to the output units.
-/

open Set Filter Metric
open scoped Topology NNReal

namespace FunahashiNakamuraRnn

variable {n : ℕ}

/-! ## Sigmoid activation -/

/-- A **sigmoid activation** suitable for continuous-time RNNs.
Extends Hornik's `IsSquashing` (bounded in [0,1], monotone, limits at ±∞)
with C¹ continuity and a bounded derivative. The bounded derivative is
essential for the global Lipschitz estimate used in the Gronwall argument.

This matches practical sigmoids (tanh, logistic) used in the paper. -/
structure IsRnnSigmoid (σ : ℝ → ℝ) : Prop where
  squashing : HornikApproximation.IsSquashing σ
  contDiff : ContDiff ℝ 1 σ
  deriv_bounded : ∃ M : ℝ, ∀ x, |deriv σ x| ≤ M

namespace IsRnnSigmoid

variable {σ : ℝ → ℝ}

/-- An RNN sigmoid takes values in [0,1]. -/
theorem zero_le (hσ : IsRnnSigmoid σ) (x : ℝ) : 0 ≤ σ x :=
  hσ.squashing.zero_le x

/-- An RNN sigmoid takes values in [0,1]. -/
theorem le_one (hσ : IsRnnSigmoid σ) (x : ℝ) : σ x ≤ 1 :=
  hσ.squashing.le_one x

/-- An RNN sigmoid is monotone nondecreasing. -/
theorem monotone (hσ : IsRnnSigmoid σ) : Monotone σ :=
  hσ.squashing.monotone

/-- An RNN sigmoid is continuous. -/
theorem continuous (hσ : IsRnnSigmoid σ) : Continuous σ :=
  hσ.contDiff.continuous

/-- An RNN sigmoid is differentiable everywhere. -/
theorem differentiable (hσ : IsRnnSigmoid σ) : Differentiable ℝ σ :=
  hσ.contDiff.differentiable (by norm_num)

/-- An RNN sigmoid is globally Lipschitz. The Lipschitz constant is
the bound on `|deriv σ|`. -/
theorem lipschitz (hσ : IsRnnSigmoid σ) : ∃ L : NNReal, LipschitzWith L σ := by
  rcases hσ.deriv_bounded with ⟨M, hM⟩
  have hM_nonneg : 0 ≤ M := by
    have h0 := hM 0
    have h_abs_nonneg : 0 ≤ |deriv σ 0| := abs_nonneg _
    linarith
  let C : NNReal := ⟨M, hM_nonneg⟩
  have h_bound : ∀ x, ‖deriv σ x‖₊ ≤ C := by
    intro x
    rw [← NNReal.coe_le_coe]
    have : (‖deriv σ x‖₊ : ℝ) = |deriv σ x| := by simp
    have hC : (C : ℝ) = M := rfl
    rw [this, hC]
    exact hM x
  exact ⟨C, lipschitzWith_of_nnNorm_deriv_le (differentiable hσ) h_bound⟩

end IsRnnSigmoid

/-! ## RNN vector field -/

/-- The vector field of a continuous-time RNN:
`du/dt = -(1/τ)u + W·σ(u)`
where `σ` is applied componentwise.

* `τ` — time constant (positive)
* `W` — recurrent weight matrix
* `σ` — activation function
* `u` — current state -/
noncomputable def rnnVectorField (τ : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ → ℝ)
    (u : Fin n → ℝ) : Fin n → ℝ :=
  -(τ⁻¹) • u + W.mulVec (σ ∘ u)

/-- The RNN vector field is continuous in `u` when `σ` is continuous. -/
theorem continuous_rnnVectorField (τ : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    {σ : ℝ → ℝ} (hσ : Continuous σ) : Continuous (rnnVectorField τ W σ) := by
  unfold rnnVectorField
  refine continuous_pi ?_
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply]
  fun_prop

/-- The RNN vector field is C¹ when `σ` is C¹. -/
theorem contDiff_rnnVectorField (τ : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) : ContDiff ℝ 1 (rnnVectorField τ W σ) := by
  unfold rnnVectorField
  refine contDiff_pi.mpr ?_
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply]
  refine ContDiff.add ?_ ?_
  · -- ContDiff ℝ 1 (fun u => -(τ⁻¹) * u i)
    refine ContDiff.mul ?_ ?_
    · exact contDiff_const
    · exact contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) i
  · -- ContDiff ℝ 1 (fun u => ∑ j, W i j * σ (u j))
    refine ContDiff.sum ?_
    intro j hj
    refine ContDiff.mul ?_ ?_
    · exact contDiff_const
    · exact hσ.comp (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) j)

/-! ## RNN solutions -/

/-- A curve `u : ℝ → Fin n → ℝ` is an RNN solution if it satisfies
`du/dt = rnnVectorField τ W σ (u t)` at all times `t`. -/
def IsRnnSolution (τ : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ → ℝ)
    (u : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, HasDerivAt u (rnnVectorField τ W σ (u t)) t

/-- An RNN solution is continuous. -/
theorem IsRnnSolution.continuous {τ : ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ → ℝ}
    {u : ℝ → Fin n → ℝ} (hu : IsRnnSolution τ W σ u) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (hu t).continuousAt

/-! ## Output projection -/

/-- Project from an augmented state space `Fin (n + m) → ℝ` to the first `n`
components (the output units). Used in the embedding construction (Step D2)
to extract the approximation of the original trajectory. -/
def rnnOutput {m : ℕ} (z : Fin (n + m) → ℝ) : Fin n → ℝ :=
  fun i => z (Fin.castAdd m i)

/-- The output projection is continuous. -/
theorem continuous_rnnOutput {m : ℕ} : Continuous (@rnnOutput n m) := by
  unfold rnnOutput
  refine continuous_pi ?_
  intro i
  exact continuous_apply (Fin.castAdd m i)

/-- The norm of the output is bounded by the norm of the full state
(sup norm on `Fin (n+m) → ℝ`). -/
theorem norm_rnnOutput_le {m : ℕ} (z : Fin (n + m) → ℝ) :
    ‖rnnOutput (n := n) z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
  intro i
  simpa [rnnOutput] using norm_le_pi_norm z (Fin.castAdd m i)

end FunahashiNakamuraRnn
