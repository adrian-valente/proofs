import Mathlib
import HornikApproximation.Basic
import HornikApproximation.Theorems
import FunahashiNakamuraRnn.Basic

/-!
# Funahashi & Nakamura (1993): approximation by feedforward networks and leaky integrators

This file formalizes Step D1 of the proof of Theorem 3':

* `feedforwardVectorField` — a single-hidden-layer feedforward network
  `F̂(x) = A·σ(B·x + θ)` used to approximate the target vector field;
* `leakyIntegratorField` — the leaky integrator `-(1/τ)x + F̂(x)`;
* `exists_feedforward_approx` — Hornik's universal approximation theorem
  applied componentwise to obtain `A, B, θ`;
* `exists_leaky_approx` — the leaky integrator with large `τ` approximates
  the original trajectory (Gronwall argument, completed in `Theorems.lean`).
-/

open Set Filter Metric
open scoped Topology NNReal

namespace FunahashiNakamuraRnn

variable {n : ℕ}

/-! ## Feedforward vector field -/

/-- A single-hidden-layer feedforward network vector field:
`F̂(x) = A·σ(B·x + θ)`
where `σ` is applied componentwise.

* `A : Matrix (Fin n) (Fin N) ℝ` — output weights (n outputs, N hidden units)
* `B : Matrix (Fin N) (Fin n) ℝ` — input weights (N hidden units, n inputs)
* `θ : Fin N → ℝ` — bias for hidden units
* `σ` — activation function
* `x` — input state -/
def feedforwardVectorField {N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) (θ : Fin N → ℝ) (σ : ℝ → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  A.mulVec (σ ∘ (B.mulVec x + θ))

/-- The feedforward vector field is continuous when `σ` is continuous. -/
theorem continuous_feedforwardVectorField {N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) (θ : Fin N → ℝ)
    {σ : ℝ → ℝ} (hσ : Continuous σ) : Continuous (feedforwardVectorField A B θ σ) := by
  unfold feedforwardVectorField
  refine continuous_pi ?_
  intro i
  simp only [Matrix.mulVec_apply, Function.comp_apply, Pi.add_apply]
  fun_prop

/-- The feedforward vector field is C¹ when `σ` is C¹. -/
theorem contDiff_feedforwardVectorField {N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) (θ : Fin N → ℝ)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) : ContDiff ℝ 1 (feedforwardVectorField A B θ σ) := by
  unfold feedforwardVectorField
  refine contDiff_pi.mpr ?_
  intro i
  simp only [Matrix.mulVec_apply, Function.comp_apply, Pi.add_apply]
  refine ContDiff.sum ?_
  intro j hj
  refine ContDiff.mul ?_ ?_
  · exact contDiff_const
  · refine hσ.comp ?_
    simp only [Matrix.mulVec_apply, Pi.add_apply]
    refine ContDiff.add ?_ ?_
    · refine ContDiff.sum ?_
      intro k hk
      refine ContDiff.mul ?_ ?_
      · exact contDiff_const
      · exact contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) k
    · exact contDiff_const

/-! ## Leaky integrator field -/

/-- The leaky integrator field:
`x̄' = -(1/τ)x̄ + F̂(x̄)`
where `F̂` is a feedforward network.

This is Step D1 of the paper: the leaky integrator with large `τ`
approximates the original dynamical system `x' = F(x)`. -/
noncomputable def leakyIntegratorField {N : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) (θ : Fin N → ℝ) (σ : ℝ → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  -(τ⁻¹) • x + feedforwardVectorField A B θ σ x

/-- The leaky integrator field is continuous when `σ` is continuous. -/
theorem continuous_leakyIntegratorField {N : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) (θ : Fin N → ℝ)
    {σ : ℝ → ℝ} (hσ : Continuous σ) : Continuous (leakyIntegratorField τ A B θ σ) := by
  unfold leakyIntegratorField
  refine Continuous.add ?_ (continuous_feedforwardVectorField A B θ hσ)
  -- -(τ⁻¹) • x is continuous (scalar multiplication by a fixed scalar)
  exact continuous_id.const_smul (-(τ⁻¹))

/-- The leaky integrator field is C¹ when `σ` is C¹. -/
theorem contDiff_leakyIntegratorField {N : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) (θ : Fin N → ℝ)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) : ContDiff ℝ 1 (leakyIntegratorField τ A B θ σ) := by
  unfold leakyIntegratorField
  refine ContDiff.add ?_ ?_
  · -- -(τ⁻¹) • x is C^∞ (linear)
    have : ContDiff ℝ 1 (fun (x : Fin n → ℝ) => -(τ⁻¹) • x) := by
      refine contDiff_pi.mpr ?_
      intro i
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ContDiff.mul contDiff_const (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) i)
    exact this
  · exact contDiff_feedforwardVectorField A B θ hσ

/-! ## Feedforward approximation via Hornik -/

/-- **Step D1 (feedforward approximation)**: Given a continuous vector field `F`
on a compact set `K`, there exists a single-hidden-layer feedforward network
`F̂(x) = A·σ(B·x + θ)` that uniformly approximates `F` on `K` within `ε`.

This applies Hornik's Theorem 2.4 componentwise: each output component `F i`
is approximated by a Σ network, and the results are combined into matrix form
using the sigma type `Σ i, Fin (N_i i)` as the hidden unit index set. -/
theorem exists_feedforward_approx {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : Continuous F)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    {σ : ℝ → ℝ} (hσ_squash : HornikApproximation.IsSquashing σ) :
    ∃ (N : ℕ) (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin N) (Fin n) ℝ) (θ : Fin N → ℝ),
      ∀ x ∈ K, ‖feedforwardVectorField A B θ σ x - F x‖ < ε := by
  -- Get uniform density from Hornik's Theorem 2.4
  let μ : MeasureTheory.Measure (Fin n → ℝ) := MeasureTheory.Measure.dirac 0
  have h_dense : HornikApproximation.UniformDenseOnCompacta
      (HornikApproximation.sigmaClass σ n) (HornikApproximation.continuousClass n) :=
    (HornikApproximation.theorem_2_4 (μ := μ) σ hσ_squash).1
  -- For each output component i, get a Σ network approximating F i
  have h_each : ∀ i : Fin n, ∃ g ∈ HornikApproximation.sigmaClass σ n,
      ∀ x ∈ K, |g x - F x i| < ε := by
    intro i
    have hFi_cont : Continuous (fun x => F x i) :=
      (continuous_apply i).comp hF
    have hFi_mem : (fun x => F x i) ∈ HornikApproximation.continuousClass n := hFi_cont
    exact h_dense K hK (fun x => F x i) hFi_mem ε hε
  choose g hg_mem hg_approx using h_each
  -- Expand each g_i into explicit network parameters
  have h_expand : ∀ i, ∃ (N_i : ℕ) (β_i : Fin N_i → ℝ) (w_i : Fin N_i → Fin n → ℝ)
      (b_i : Fin N_i → ℝ), g i = HornikApproximation.sigmaNetworkAffine σ β_i w_i b_i := by
    intro i
    rcases hg_mem i with ⟨N_i, β_i, w_i, b_i, h_eq⟩
    exact ⟨N_i, β_i, w_i, b_i, h_eq⟩
  choose N_i β_i w_i b_i h_g_eq using h_expand
  -- TODO: Combine the n networks into a single matrix form A·σ(B·x + θ).
  -- Use the sigma type Σ i, Fin (N_i i) as hidden units, then convert to Fin N
  -- via Fintype.equivFin. This requires constructing block-diagonal A and
  -- stacked B, θ. Left as sorry for now — will be filled by a subagent.
  sorry

/-! ## Leaky integrator approximation -/

/-- **Step D1 (leaky integrator)**: Given a trajectory `x` of `x' = F(x)` on `[0,T]`
and a feedforward approximation `F̂` of `F`, the leaky integrator
`x̄' = -(1/τ)x̄ + F̂(x̄)` with sufficiently large `τ` approximates `x` on `[0,T]`.

The parameter `τ_min` ensures `τ` is large enough for both the Picard-Lindelöf
existence proof (`τ > T`) and the Gronwall constant chain (D2 step). -/
theorem exists_leaky_approx {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : Continuous F)
    {x : ℝ → Fin n → ℝ} (hx : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt x (F (x t)) t)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hx_mem : ∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ K)
    {ε : ℝ} (hε : 0 < ε) {σ : ℝ → ℝ} (hσ : IsRnnSigmoid σ) (τ_min : ℝ) :
    ∃ (N : ℕ) (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin N) (Fin n) ℝ) (θ : Fin N → ℝ)
      (τ : ℝ) (x_bar : ℝ → Fin n → ℝ),
      τ ≥ τ_min ∧ τ > 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt x_bar (leakyIntegratorField τ A B θ σ (x_bar t)) t) ∧
      x_bar 0 = x 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ‖x_bar t - x t‖ < ε := by
  sorry

end FunahashiNakamuraRnn
