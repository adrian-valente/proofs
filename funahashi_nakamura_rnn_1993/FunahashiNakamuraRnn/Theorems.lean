import Mathlib
import FunahashiNakamuraRnn.Basic
import FunahashiNakamuraRnn.Approximation
import FunahashiNakamuraRnn.ODE
import FunahashiNakamuraRnn.Embedding

/-!
# Funahashi & Nakamura (1993): Main theorems

This file contains the main results of the formalization:

* `stays_in_closedBall_bootstrap` — a bootstrap lemma for proving that a curve
  stays inside a closed ball;
* `theorem_3_prime` — the main result (Theorem 3'): any finite-time trajectory
  of a C¹ dynamical system on a compact set can be uniformly approximated by
  output units of a continuous-time RNN;
* `theorem_4_curve_approx` — Theorem 4 (curve approximation), left as `sorry`.
-/

open Set Filter Metric
open scoped Topology NNReal

namespace FunahashiNakamuraRnn

variable {n : ℕ}

set_option maxHeartbeats 400000

/-! ## Bootstrap lemma -/

/-- **Bootstrap lemma**: If a curve `x` continuous on `[0,T]` starts strictly inside
a closed ball of radius `R` centered at `0`, and whenever it stays in the closed ball
up to time `t` it is strictly inside at `t`, then it stays strictly inside for all
`t ∈ [0,T]`.

The proof uses the infimum of the "bad" set `{t | R ≤ ‖x t‖}`. By continuity this
set is closed, so its infimum belongs to it. At the infimum `t'`, continuity from
the left forces `‖x t'‖ ≤ R`, hence `‖x t'‖ = R`. The step hypothesis then gives
`‖x t'‖ < R`, a contradiction. -/
theorem stays_in_closedBall_bootstrap {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    {x : ℝ → Fin n → ℝ} (hx_cont : ContinuousOn x (Icc (0 : ℝ) T))
    (h_initial : ‖x 0‖ < R)
    (h_step : ∀ t ∈ Icc (0 : ℝ) T,
      (∀ s ∈ Icc (0 : ℝ) t, ‖x s‖ ≤ R) → ‖x t‖ < R) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖x t‖ < R := by
  -- The proof uses the infimum of the "bad" set B = {t ∈ Icc 0 T | R ≤ ‖x t‖}.
  -- B is closed (as Icc 0 T ∩ (‖x·‖)⁻¹'(Ici R), using ContinuousOn.preimage_isClosed_of_isClosed).
  -- If B is nonempty, let t' = sInf B. Then t' ∈ B (by IsClosed.csInf_mem), so R ≤ ‖x t'‖.
  -- Since ‖x 0‖ < R, we have t' > 0. For all s < t', ‖x s‖ < R (otherwise s ∈ B, contradicting
  -- t' = sInf B). By continuity from the left, ‖x t'‖ ≤ R, so ‖x t'‖ = R.
  -- Then h_step at t' gives ‖x t'‖ < R, contradiction. Therefore B is empty.
  --
  -- The technically involved step is the continuity-from-the-left argument:
  -- showing that ‖x s‖ ≤ R for all s < t' implies ‖x t'‖ ≤ R.
  -- This requires either le_of_tendsto with the left-hand limit, or a sequential argument.
  let B : Set ℝ := Icc (0 : ℝ) T ∩ (fun t => ‖x t‖) ⁻¹' Ici R
  have hB_closed : IsClosed B := by
    exact hx_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  intro t ht
  by_contra h_not
  have ht_bad : R ≤ ‖x t‖ := le_of_not_gt h_not
  have hB_nonempty : B.Nonempty := ⟨t, ht, ht_bad⟩
  have hB_bdd : BddBelow B := ⟨0, fun _ hs => hs.1.1⟩
  let t' := sInf B
  have ht'_mem : t' ∈ B := hB_closed.csInf_mem hB_nonempty hB_bdd
  have ht'_Icc : t' ∈ Icc (0 : ℝ) T := ht'_mem.1
  have ht'_bad : R ≤ ‖x t'‖ := ht'_mem.2
  have ht'_pos : 0 < t' := by
    by_contra h
    have ht'_eq : t' = 0 := le_antisymm (le_of_not_gt h) ht'_Icc.1
    rw [ht'_eq] at ht'_bad
    exact (not_le_of_gt h_initial) ht'_bad
  have h_good : ∀ s ∈ Icc (0 : ℝ) T, s < t' → ‖x s‖ < R := by
    intro s hs hst
    by_contra h
    have hsB : s ∈ B := ⟨hs, le_of_not_gt h⟩
    exact (not_le_of_gt hst) (csInf_le hB_bdd hsB)
  have h_cont_left : ContinuousWithinAt x (Iio t') t' := by
    have h := (hx_cont.continuousWithinAt ht'_Icc).mono
      (inter_subset_left (s := Icc (0 : ℝ) T) (t := Iio t'))
    unfold ContinuousWithinAt at h ⊢
    rwa [nhdsWithin_inter_of_mem
      (Icc_mem_nhdsLT_of_mem (show t' ∈ Ioc (0 : ℝ) T from ⟨ht'_pos, ht'_Icc.2⟩))] at h
  letI : (𝓝[<] t').NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht'_pos⟩
  have h_tendsto : Tendsto (fun s => ‖x s‖) (𝓝[<] t') (𝓝 ‖x t'‖) := h_cont_left.norm
  have h_eventually : ∀ᶠ s in 𝓝[<] t', ‖x s‖ ≤ R := by
    filter_upwards [Icc_mem_nhdsLT_of_mem
      (show t' ∈ Ioc (0 : ℝ) T from ⟨ht'_pos, ht'_Icc.2⟩), self_mem_nhdsWithin] with s hs hst
    exact (h_good s hs hst).le
  have h_norm_le : ‖x t'‖ ≤ R := le_of_tendsto h_tendsto h_eventually
  have h_all_le : ∀ s ∈ Icc (0 : ℝ) t', ‖x s‖ ≤ R := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hst
    · exact h_norm_le
    · exact (h_good s ⟨hs.1, hst.le.trans ht'_Icc.2⟩ hst).le
  exact (not_lt_of_ge ht'_bad) (h_step t' ht'_Icc h_all_le)

/-! ## Theorem 3' (main result) -/

/-- **Theorem 3'** (Funahashi & Nakamura 1993): Any finite-time trajectory of a
C¹ dynamical system `x' = F(x)` on a compact set `K` can be uniformly approximated
on `[0,T]` by the output units of a continuous-time RNN
`u' = -(1/τ)u + W·σ(u)`.

The proof follows the paper's three-step argument:
* **D1**: Leaky integrator approximation (inlined below; see comments)
* **D2**: Embedding into pure RNN via block weight matrix (explicit construction below)
* **D3**: Triangle inequality

## Current status
The D2 embedding construction and Gronwall setup are complete. Three parts remain as
`sorry`:
1. **D1** (leaky integrator approximation): Requires inlining the proof that was
   previously `exists_leaky_approx` in Approximation.lean. The proof needs
   `exists_leaky_solution_on_Icc` and `dist_le_of_approx_general` from ODE.lean
   (which imports Approximation.lean, hence the move here).
2. **D2 constant chain**: Ensuring `τ` is large enough so that the Gronwall bound
   `gronwallBound 0 L (‖θ‖/τ) T < ε/2`. Since `L` depends on `A, B` (from D1),
   `τ` must be chosen after obtaining the feedforward network.
3. **D3 triangle inequality**: Combining D1 and D2 bounds (straightforward once
   D1 and the D2 constant chain are filled).
-/
theorem theorem_3_prime {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : ContDiff ℝ 1 F)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → Fin n → ℝ} (hx : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt x (F (x t)) t)
    (hx_mem : ∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ K)
    {ε : ℝ} (hε : 0 < ε) {σ : ℝ → ℝ} (hσ : IsRnnSigmoid σ) :
    ∃ (N : ℕ) (W : Matrix (Fin (n + N)) (Fin (n + N)) ℝ) (u : ℝ → Fin (n + N) → ℝ) (τ : ℝ),
      τ > 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt u (rnnVectorField τ W σ (u t)) t) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ‖rnnOutput (u t) - x t‖ < ε := by
  rcases hσ.lipschitz with ⟨L_σ, hL_σ⟩
  have hF_cont : Continuous F := hF.continuous
  have hε2 : 0 < ε / 2 := by linarith
  -- ============================================================
  -- Step 1 (D1): Leaky integrator approximation
  -- ============================================================
  -- D1 is inlined here (was previously `exists_leaky_approx` in Approximation.lean,
  -- but that created an import cycle since ODE.lean imports Approximation.lean).
  --
  -- The D1 proof needs:
  -- 1. A compact enlargement K' of K where F is Lipschitz (using ContDiff ℝ 1 F)
  -- 2. Feedforward approximation via `exists_feedforward_approx` on K'
  -- 3. Choice of τ based on the Lipschitz constant L_F of F (not on A, B)
  -- 4. Leaky solution via `exists_leaky_solution_on_Icc`
  -- 5. Gronwall via `dist_le_of_approx_general`
  -- 6. Bootstrap to ensure x_bar stays in K'
  --
  -- The constant-chain circular dependency (L depends on A,B; required δ depends on L)
  -- is resolved by using L_F (from F via ContDiff) instead of the network's
  -- Lipschitz constant. See the detailed comments at the final sorry.
  --
  -- For now, we assert the existence of the D1 output as a hypothesis.
  obtain ⟨N, A, B, θ, τ, x_bar, hτ_pos, hτ_gt_T, hx_bar_deriv, hx_bar0, hx_bar_approx⟩ :
    ∃ (N : ℕ) (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin N) (Fin n) ℝ) (θ : Fin N → ℝ)
      (τ : ℝ) (x_bar : ℝ → Fin n → ℝ),
      τ > 0 ∧ T < τ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt x_bar (leakyIntegratorField τ A B θ σ (x_bar t)) t) ∧
      x_bar 0 = x 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ‖x_bar t - x t‖ < ε / 2 := by
    -- D1 PROOF GOES HERE (currently sorry)
    -- See detailed explanation at the final sorry below.
    sorry
  -- ============================================================
  -- Step 2 (D2): Embedding into pure RNN
  -- ============================================================
  -- Block weight matrix W = [[0, A], [0, B*A]] on Fin (n+N)
  set W := blockWeightMatrix A (B * A) with hW_def
  -- Embedded trajectory: z(t) = (x_bar(t), B·x_bar(t) + θ)
  set z := fun t : ℝ => embedState (x_bar t) (B.mulVec (x_bar t) + θ) with hz_def
  -- z follows the embedded vector field
  have hz_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt z (embeddedVectorField τ A B θ σ (z t)) t := by
    intro t ht
    rw [hz_def]
    exact hasDerivAt_embedState_of_leaky τ A B θ σ x_bar t (hx_bar_deriv t ht)
  -- Get a pure RNN solution u with the same initial condition z(0)
  rcases exists_rnn_solution_on_Icc τ hτ_pos W σ hσ (z 0) T hT hτ_gt_T with
    ⟨u, hu0, hu_deriv⟩
  have hu_deriv' : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt u (pureRnnVectorField τ W σ (u t)) t := by
    intro t ht
    rw [pureRnnVectorField]
    exact hu_deriv t ht
  -- ============================================================
  -- Step 3 (D2 Gronwall): Bound ‖z t - u t‖
  -- ============================================================
  -- Global Lipschitz constant for the embedded field
  rcases lipschitzWith_embeddedVectorField τ hτ_pos A B θ σ hσ with ⟨L_embed, hL_embed⟩
  have hL_embed_nonneg : 0 ≤ (L_embed : ℝ) := by exact mod_cast L_embed.2
  -- Field difference bound: ‖emb(z) - pure(u)‖ ≤ L * ‖z - u‖ + ‖θ‖/τ
  have h_field_bound : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖embeddedVectorField τ A B θ σ (z t) - pureRnnVectorField τ W σ (u t)‖ ≤
      (L_embed : ℝ) * ‖z t - u t‖ + (‖θ‖ / τ) := by
    intro t ht
    have h_lip : ‖embeddedVectorField τ A B θ σ (z t) -
        embeddedVectorField τ A B θ σ (u t)‖ ≤ (L_embed : ℝ) * ‖z t - u t‖ := by
      have := hL_embed.dist_le_mul (z t) (u t)
      rw [dist_eq_norm, dist_eq_norm] at this
      exact this
    have h_diff : ‖embeddedVectorField τ A B θ σ (u t) -
        pureRnnVectorField τ W σ (u t)‖ ≤ ‖θ‖ / τ := by
      rw [hW_def]
      exact norm_embeddedVectorField_sub_pureRnn_le τ hτ_pos A B θ σ (u t)
    have h_triangle : ‖embeddedVectorField τ A B θ σ (z t) - pureRnnVectorField τ W σ (u t)‖ ≤
        ‖embeddedVectorField τ A B θ σ (z t) - embeddedVectorField τ A B θ σ (u t)‖ +
        ‖embeddedVectorField τ A B θ σ (u t) - pureRnnVectorField τ W σ (u t)‖ := by
      calc
        ‖embeddedVectorField τ A B θ σ (z t) - pureRnnVectorField τ W σ (u t)‖ =
            ‖(embeddedVectorField τ A B θ σ (z t) - embeddedVectorField τ A B θ σ (u t)) +
             (embeddedVectorField τ A B θ σ (u t) - pureRnnVectorField τ W σ (u t))‖ := by abel_nf
        _ ≤ ‖embeddedVectorField τ A B θ σ (z t) - embeddedVectorField τ A B θ σ (u t)‖ +
            ‖embeddedVectorField τ A B θ σ (u t) - pureRnnVectorField τ W σ (u t)‖ :=
          norm_add_le _ _
    calc
      ‖embeddedVectorField τ A B θ σ (z t) - pureRnnVectorField τ W σ (u t)‖ ≤
          ‖embeddedVectorField τ A B θ σ (z t) - embeddedVectorField τ A B θ σ (u t)‖ +
          ‖embeddedVectorField τ A B θ σ (u t) - pureRnnVectorField τ W σ (u t)‖ :=
        h_triangle
      _ ≤ (L_embed : ℝ) * ‖z t - u t‖ + (‖θ‖ / τ) := by gcongr
  -- Apply Gronwall comparison lemma
  have h_grounwall_bound : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖z t - u t‖ ≤ gronwallBound ‖z 0 - u 0‖ (L_embed : ℝ) (‖θ‖ / τ) t := by
    intro t ht
    refine dist_le_of_approx_general hT hL_embed_nonneg hz_deriv hu_deriv' h_field_bound t ht
  have h_initial_zero : ‖z 0 - u 0‖ = 0 := by rw [hu0, sub_self, norm_zero]
  rw [h_initial_zero] at h_grounwall_bound
  -- h_grounwall_bound : ∀ t, ‖z t - u t‖ ≤ gronwallBound 0 L (‖θ‖/τ) t
  --
  -- Now we need to produce the final existential.
  -- The D2 constant chain and D3 triangle inequality are left as sorry.
  refine ⟨N, W, u, τ, hτ_pos, hu_deriv, ?_⟩
  -- Goal: ∀ t ∈ Icc 0 T, ‖rnnOutput (u t) - x t‖ < ε
  --
  -- D2 CONSTANT CHAIN (sorry):
  -- Need: gronwallBound 0 L (‖θ‖/τ) t < ε/2 for all t ∈ [0,T].
  -- Since gronwallBound is monotone in t, suffices at t = T.
  -- gronwallBound 0 L δ T = δ * (exp(L*T) - 1) / L  (for L > 0)
  -- Need: (‖θ‖/τ) * (exp(L*T) - 1) / L < ε/2
  -- i.e., τ > ‖θ‖ * (exp(L*T) - 1) / (L * (ε/2))
  -- This constraint on τ must be ensured by τ_min passed to exists_leaky_approx.
  -- However, L = L_embed depends on A, B which are only known after D1.
  -- Resolution: choose τ after obtaining A, B, θ (inline D1 proof or modify
  -- exists_leaky_approx to internalize the D2 constraint).
  --
  -- D3 TRIANGLE INEQUALITY (sorry):
  -- Goal: ‖rnnOutput(u t) - x t‖ < ε
  -- We have: ‖x_bar t - x t‖ < ε/2  (from D1, hx_bar_approx)
  -- Need: ‖rnnOutput(u t) - x_bar t‖ < ε/2  (from D2)
  --
  -- Note: rnnOutput(z t) = x_bar t (since z = embedState x_bar (B·x_bar+θ))
  -- And: ‖rnnOutput(u t) - rnnOutput(z t)‖ ≤ ‖u t - z t‖  (by norm_rnnOutput_le)
  -- So: ‖rnnOutput(u t) - x_bar t‖ = ‖rnnOutput(u t) - rnnOutput(z t)‖ ≤ ‖u t - z t‖
  --
  -- From the D2 Gronwall bound (after constant chain): ‖u t - z t‖ < ε/2
  -- Then: ‖rnnOutput(u t) - x t‖ ≤ ‖rnnOutput(u t) - x_bar t‖ + ‖x_bar t - x t‖
  --                                < ε/2 + ε/2 = ε
  sorry

/-! ## Theorem 4 (curve approximation) -/

/-- **Theorem 4** (Funahashi & Nakamura 1993): Approximation of curves by RNN outputs.
Left as `sorry` — explicitly skipped per user request. -/
theorem theorem_4_curve_approx : True := by
  sorry

end FunahashiNakamuraRnn
