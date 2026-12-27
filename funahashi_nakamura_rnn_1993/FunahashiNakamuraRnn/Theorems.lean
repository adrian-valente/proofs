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
* **D1**: Leaky integrator approximation, using a compact enlargement and a
  bootstrap argument to keep the approximating trajectory where `F` is Lipschitz;
* **D2**: Embedding into a pure RNN via a block weight matrix;
* **D3**: Triangle inequality.

The time constant `τ` is chosen after the feedforward network is known, so the
same `τ` satisfies both Gronwall constant chains.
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
  have hx_cont : ContinuousOn x (Icc (0 : ℝ) T) :=
    HasDerivAt.continuousOn hx
  obtain ⟨MK, hMK⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := x) hx_cont
  let M : ℝ := max MK Mx
  have hM_nonneg : 0 ≤ M := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
    exact (norm_nonneg (x 0)).trans ((hMx 0 h0).trans (le_max_right _ _))
  have hK_norm : ∀ y ∈ K, ‖y‖ ≤ M := by
    intro y hy
    exact (hMK y hy).trans (le_max_left _ _)
  have hx_norm : ∀ t ∈ Icc (0 : ℝ) T, ‖x t‖ ≤ M := by
    intro t ht
    exact (hMx t ht).trans (le_max_right _ _)
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min hε2 (by norm_num)
  have hη_eps : η ≤ ε / 2 := min_le_left _ _
  have hη_half : η ≤ 1 / 2 := min_le_right _ _
  let R : ℝ := M + 1
  let K' : Set (Fin n → ℝ) := Metric.closedBall 0 R
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hK'_compact : IsCompact K' := ProperSpace.isCompact_closedBall _ _
  have hK'_convex : Convex ℝ K' := convex_closedBall _ _
  have hK_sub_K' : K ⊆ K' := by
    intro y hy
    rw [show K' = Metric.closedBall 0 R from rfl, Metric.mem_closedBall, dist_zero_right]
    exact (hK_norm y hy).trans (by dsimp [R]; linarith)
  have hx_mem_K' : ∀ t ∈ Icc (0 : ℝ) T, x t ∈ K' := by
    intro t ht
    exact hK_sub_K' (hx_mem t ht)
  rcases hF.contDiffOn.exists_lipschitzOnWith (by norm_num) hK'_convex hK'_compact with
    ⟨L_F, hL_F⟩
  let K₀ : ℝ := (L_F : ℝ) + 1
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  let C : ℝ := (Real.exp (K₀ * T) - 1) / K₀
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK₀_pos.le hT))) hK₀_pos.le
  let δ : ℝ := η / (4 * (C + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  rcases exists_feedforward_approx hF_cont hK'_compact hδ_pos hσ.squashing with
    ⟨N, A, B, θ, h_ff_approx⟩
  let L1 : NNReal := Classical.choose
    (lipschitzWith_embeddedVectorField 1 zero_lt_one A B θ σ hσ)
  have hL1 : LipschitzWith L1 (embeddedVectorField 1 A B θ σ) :=
    Classical.choose_spec (lipschitzWith_embeddedVectorField 1 zero_lt_one A B θ σ hσ)
  let Lmax : ℝ := (L1 : ℝ) + 1
  have hLmax_pos : 0 < Lmax := by dsimp [Lmax]; positivity
  let C2 : ℝ := (Real.exp (Lmax * T) - 1) / Lmax
  let τD1 : ℝ := 4 * M * (C + 1) / η
  let τD2 : ℝ := ‖θ‖ * C2 / (ε / 2)
  let τ : ℝ := max (T + 1) (max 1 (max τD1 (τD2 + 1)))
  have hτ_one : 1 ≤ τ := by
    dsimp [τ]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hτ_pos : 0 < τ := by linarith
  have hτ_gt_T : T < τ := by
    have h : T + 1 ≤ τ := by dsimp [τ]; exact le_max_left _ _
    linarith
  have hτD1_le : τD1 ≤ τ := by
    dsimp [τ]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hτD2_lt : τD2 < τ := by
    have h : τD2 + 1 ≤ τ := by
      dsimp [τ]
      exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  have hτ_inv_le : τ⁻¹ ≤ 1 := by
    rw [inv_eq_one_div, div_le_one hτ_pos]
    exact hτ_one
  have hM_div_τ : M / τ ≤ η / (4 * (C + 1)) := by
    rw [div_le_div_iff₀ hτ_pos (by positivity : 0 < 4 * (C + 1))]
    have h := (div_le_iff₀ hη_pos).mp hτD1_le
    nlinarith
  rcases exists_leaky_solution_on_Icc τ hτ_pos A B θ σ hσ (x 0) T hT hτ_gt_T with
    ⟨x_bar, hx_bar0, hx_bar_deriv⟩
  have h_add_nonneg : 0 ≤ δ + M / τ := by positivity
  have h_gronwall_lt : ∀ t ∈ Icc (0 : ℝ) T,
      gronwallBound 0 K₀ (δ + M / τ) t < η := by
    intro t ht
    calc
      gronwallBound 0 K₀ (δ + M / τ) t ≤ gronwallBound 0 K₀ (δ + M / τ) T :=
        gronwallBound_mono (le_refl 0) h_add_nonneg hK₀_pos.le ht.2
      _ = (δ + M / τ) * C := by
        rw [gronwallBound_of_K_ne_0 hK₀_pos.ne.symm]
        simp only [zero_mul, zero_add]
        dsimp [C]
        field_simp [hK₀_pos.ne.symm]
      _ ≤ (η / (2 * (C + 1))) * C := by
        apply mul_le_mul_of_nonneg_right _ hC_nonneg
        have hδ_le : δ ≤ η / (4 * (C + 1)) := by dsimp [δ]; exact le_rfl
        have htwo : η / (2 * (C + 1)) = η / (4 * (C + 1)) + η / (4 * (C + 1)) := by
          field_simp [show C + 1 ≠ 0 by positivity]
          <;> ring
        rw [htwo]
        linarith
      _ < η := by
        have hC_lt : C / (C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        calc
          (η / (2 * (C + 1))) * C = (η / 2) * (C / (C + 1)) := by
            field_simp [show C + 1 ≠ 0 by positivity]
            <;> ring
          _ < (η / 2) * 1 := mul_lt_mul_of_pos_left hC_lt (by positivity)
          _ < η := by linarith
  have h_field_bound : ∀ t ∈ Icc (0 : ℝ) T, x_bar t ∈ K' →
      ‖leakyIntegratorField τ A B θ σ (x_bar t) - F (x t)‖ ≤
        K₀ * ‖x_bar t - x t‖ + (δ + M / τ) := by
    intro t ht hx_bar_mem
    have h_ff := (h_ff_approx (x_bar t) hx_bar_mem).le
    have h_F_lip := hL_F.norm_sub_le hx_bar_mem (hx_mem_K' t ht)
    have h_leak : ‖-(τ⁻¹) • (x_bar t - x t)‖ ≤ τ⁻¹ * ‖x_bar t - x t‖ := by
      rw [norm_smul]
      simp [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ_pos), abs_of_pos hτ_pos]
    have h_leak_x : ‖-(τ⁻¹) • x t‖ ≤ M / τ := by
      rw [norm_smul]
      simp only [Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hτ_pos), abs_of_pos hτ_pos]
      calc
        τ⁻¹ * ‖x t‖ ≤ τ⁻¹ * M :=
          mul_le_mul_of_nonneg_left (hx_norm t ht) (inv_pos.mpr hτ_pos).le
        _ = M / τ := by field_simp [hτ_pos.ne.symm]
    have h_decomp : leakyIntegratorField τ A B θ σ (x_bar t) - F (x t) =
        (-(τ⁻¹) • (x_bar t - x t)) + (-(τ⁻¹) • x t) +
          (feedforwardVectorField A B θ σ (x_bar t) - F (x_bar t)) +
          (F (x_bar t) - F (x t)) := by
      simp only [leakyIntegratorField, smul_sub, neg_smul, one_smul]
      abel
    rw [h_decomp]
    calc
      ‖(-(τ⁻¹) • (x_bar t - x t)) + (-(τ⁻¹) • x t) +
          (feedforwardVectorField A B θ σ (x_bar t) - F (x_bar t)) +
          (F (x_bar t) - F (x t))‖ ≤
          ‖-(τ⁻¹) • (x_bar t - x t)‖ + ‖-(τ⁻¹) • x t‖ +
          ‖feedforwardVectorField A B θ σ (x_bar t) - F (x_bar t)‖ +
          ‖F (x_bar t) - F (x t)‖ := by
        calc
          _ ≤ ‖(-(τ⁻¹) • (x_bar t - x t)) + (-(τ⁻¹) • x t) +
              (feedforwardVectorField A B θ σ (x_bar t) - F (x_bar t))‖ +
              ‖F (x_bar t) - F (x t)‖ := norm_add_le _ _
          _ ≤ (‖(-(τ⁻¹) • (x_bar t - x t)) + (-(τ⁻¹) • x t)‖ +
              ‖feedforwardVectorField A B θ σ (x_bar t) - F (x_bar t)‖) +
              ‖F (x_bar t) - F (x t)‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ((‖-(τ⁻¹) • (x_bar t - x t)‖ + ‖-(τ⁻¹) • x t‖) +
              ‖feedforwardVectorField A B θ σ (x_bar t) - F (x_bar t)‖) +
              ‖F (x_bar t) - F (x t)‖ := by gcongr; exact norm_add_le _ _
          _ = _ := by ring
      _ ≤ τ⁻¹ * ‖x_bar t - x t‖ + M / τ + δ + (L_F : ℝ) * ‖x_bar t - x t‖ := by
        gcongr
      _ ≤ K₀ * ‖x_bar t - x t‖ + (δ + M / τ) := by
        dsimp [K₀]
        have hτ_inv_nonneg : 0 ≤ τ⁻¹ := (inv_pos.mpr hτ_pos).le
        have hnorm : 0 ≤ ‖x_bar t - x t‖ := norm_nonneg _
        nlinarith
  have h_dist_le : ∀ t ∈ Icc (0 : ℝ) T, (∀ s ∈ Icc (0 : ℝ) t, x_bar s ∈ K') →
      ‖x_bar t - x t‖ ≤ gronwallBound 0 K₀ (δ + M / τ) t := by
    intro t ht hmem
    have hinitial : ‖x_bar 0 - x 0‖ = 0 := by rw [hx_bar0, sub_self, norm_zero]
    have h := dist_le_of_approx_general (T := t) (L := K₀) (δ := δ + M / τ)
      ht.1 hK₀_pos.le
      (fun s hs => hx_bar_deriv s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => hx s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => h_field_bound s ⟨hs.1, hs.2.trans ht.2⟩ (hmem s hs)) t ⟨ht.1, le_rfl⟩
    rwa [hinitial] at h
  have hx_bar_mem : ∀ t ∈ Icc (0 : ℝ) T, x_bar t ∈ K' := by
    intro t ht
    have hball : ∀ t ∈ Icc (0 : ℝ) T, ‖x_bar t‖ < R := by
      apply stays_in_closedBall_bootstrap hT hR_pos
        (HasDerivAt.continuousOn hx_bar_deriv)
      · rw [hx_bar0]
        exact lt_of_le_of_lt (hK_norm (x 0) (hx_mem 0 ⟨le_rfl, hT⟩)) (by dsimp [R]; linarith)
      · intro t ht h_stay
        have hmem : ∀ s ∈ Icc (0 : ℝ) t, x_bar s ∈ K' := by
          intro s hs
          rw [show K' = Metric.closedBall 0 R from rfl, Metric.mem_closedBall, dist_zero_right]
          exact h_stay s hs
        have hdist := (h_dist_le t ht hmem).trans_lt (h_gronwall_lt t ht)
        have hxnorm := hx_norm t ht
        calc
          ‖x_bar t‖ ≤ ‖x_bar t - x t‖ + ‖x t‖ := by
            simpa only [sub_add_cancel] using norm_add_le (x_bar t - x t) (x t)
          _ < η + M := add_lt_add_of_lt_of_le hdist hxnorm
          _ < R := by dsimp [R]; linarith
    rw [show K' = Metric.closedBall 0 R from rfl, Metric.mem_closedBall, dist_zero_right]
    exact (hball t ht).le
  have hx_bar_approx : ∀ t ∈ Icc (0 : ℝ) T, ‖x_bar t - x t‖ < ε / 2 := by
    intro t ht
    have h := (h_dist_le t ht (fun s hs => hx_bar_mem s ⟨hs.1, hs.2.trans ht.2⟩)).trans_lt
      (h_gronwall_lt t ht)
    exact h.trans_le hη_eps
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
  -- Global Lipschitz constant for the embedded field.  The constant at τ = 1
  -- plus one works for every τ ≥ 1, since the additional leak is a contraction.
  let L_embed : NNReal := Real.toNNReal Lmax
  have hL_embed_coe : (L_embed : ℝ) = Lmax := Real.coe_toNNReal Lmax hLmax_pos.le
  have hL_embed : LipschitzWith L_embed (embeddedVectorField τ A B θ σ) := by
    refine LipschitzWith.of_dist_le' (K := Lmax) ?_
    intro v w
    have h_sub : embeddedVectorField τ A B θ σ v - embeddedVectorField τ A B θ σ w =
        (embeddedVectorField 1 A B θ σ v - embeddedVectorField 1 A B θ σ w) +
          Fin.append ((1 - τ⁻¹) • (rnnOutput v - rnnOutput w))
            ((1 - τ⁻¹) • (rnnHidden v - rnnHidden w)) := by
      ext i
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i
      · simp only [embeddedVectorField, Fin.append_left, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, rnnOutput, rnnHidden, Matrix.mulVec_sub,
          Function.comp_apply, inv_one]
        ring
      · simp only [embeddedVectorField, Fin.append_right, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, rnnOutput, rnnHidden, Matrix.mulVec_sub,
          Function.comp_apply, inv_one]
        ring
    rw [dist_eq_norm, dist_eq_norm, h_sub]
    have h_base : ‖embeddedVectorField 1 A B θ σ v - embeddedVectorField 1 A B θ σ w‖ ≤
        (L1 : ℝ) * ‖v - w‖ := by
      have h := hL1.dist_le_mul v w
      rwa [dist_eq_norm, dist_eq_norm] at h
    have h_coeff : 0 ≤ 1 - τ⁻¹ := by linarith
    have h_out : ‖rnnOutput v - rnnOutput w‖ ≤ ‖v - w‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
      intro i
      simpa only [rnnOutput, Pi.sub_apply] using
        norm_le_pi_norm (v - w) (Fin.castAdd N i)
    have h_hidden : ‖rnnHidden v - rnnHidden w‖ ≤ ‖v - w‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
      intro j
      simpa only [rnnHidden, Pi.sub_apply] using
        norm_le_pi_norm (v - w) (Fin.natAdd n j)
    have h_append : ‖Fin.append ((1 - τ⁻¹) • (rnnOutput v - rnnOutput w))
        ((1 - τ⁻¹) • (rnnHidden v - rnnHidden w))‖ ≤ (1 - τ⁻¹) * ‖v - w‖ := by
      have h_norm_append : ‖Fin.append ((1 - τ⁻¹) • (rnnOutput v - rnnOutput w))
          ((1 - τ⁻¹) • (rnnHidden v - rnnHidden w))‖ ≤
          max ‖(1 - τ⁻¹) • (rnnOutput v - rnnOutput w)‖
            ‖(1 - τ⁻¹) • (rnnHidden v - rnnHidden w)‖ := by
        refine (pi_norm_le_iff_of_nonneg
          ((norm_nonneg _).trans (le_max_left _ _))).mpr ?_
        intro i
        refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i
        · simp only [Fin.append_left]
          exact (norm_le_pi_norm _ i').trans (le_max_left _ _)
        · simp only [Fin.append_right]
          exact (norm_le_pi_norm _ j').trans (le_max_right _ _)
      refine h_norm_append.trans (max_le ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h_coeff]
        exact mul_le_mul_of_nonneg_left h_out h_coeff
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h_coeff]
        exact mul_le_mul_of_nonneg_left h_hidden h_coeff
    calc
      ‖(embeddedVectorField 1 A B θ σ v - embeddedVectorField 1 A B θ σ w) +
          Fin.append ((1 - τ⁻¹) • (rnnOutput v - rnnOutput w))
            ((1 - τ⁻¹) • (rnnHidden v - rnnHidden w))‖ ≤
          ‖embeddedVectorField 1 A B θ σ v - embeddedVectorField 1 A B θ σ w‖ +
          ‖Fin.append ((1 - τ⁻¹) • (rnnOutput v - rnnOutput w))
            ((1 - τ⁻¹) • (rnnHidden v - rnnHidden w))‖ := norm_add_le _ _
      _ ≤ (L1 : ℝ) * ‖v - w‖ + (1 - τ⁻¹) * ‖v - w‖ := add_le_add h_base h_append
      _ ≤ Lmax * ‖v - w‖ := by
        dsimp [Lmax]
        have hτ_inv_nonneg : 0 ≤ τ⁻¹ := (inv_pos.mpr hτ_pos).le
        have hnorm : 0 ≤ ‖v - w‖ := norm_nonneg _
        nlinarith
  have hL_embed_nonneg : 0 ≤ (L_embed : ℝ) := by
    rw [hL_embed_coe]
    exact hLmax_pos.le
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
  have h_gronwall_bound : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖z t - u t‖ ≤ gronwallBound ‖z 0 - u 0‖ (L_embed : ℝ) (‖θ‖ / τ) t := by
    intro t ht
    refine dist_le_of_approx_general hT hL_embed_nonneg hz_deriv hu_deriv' h_field_bound t ht
  have h_initial_zero : ‖z 0 - u 0‖ = 0 := by rw [hu0, sub_self, norm_zero]
  rw [h_initial_zero] at h_gronwall_bound
  refine ⟨N, W, u, τ, hτ_pos, hu_deriv, ?_⟩
  -- D2 constant chain and D3 triangle inequality.
  rw [hL_embed_coe] at h_gronwall_bound
  have hθ_div_nonneg : 0 ≤ ‖θ‖ / τ := div_nonneg (norm_nonneg _) hτ_pos.le
  have hD2_gronwall_lt : ∀ t ∈ Icc (0 : ℝ) T,
      gronwallBound 0 Lmax (‖θ‖ / τ) t < ε / 2 := by
    intro t ht
    calc
      gronwallBound 0 Lmax (‖θ‖ / τ) t ≤ gronwallBound 0 Lmax (‖θ‖ / τ) T :=
        gronwallBound_mono (le_refl 0) hθ_div_nonneg hLmax_pos.le ht.2
      _ = (‖θ‖ / τ) * C2 := by
        rw [gronwallBound_of_K_ne_0 hLmax_pos.ne.symm]
        simp only [zero_mul, zero_add]
        dsimp [C2]
        field_simp [hLmax_pos.ne.symm]
      _ < ε / 2 := by
        rw [show (‖θ‖ / τ) * C2 = (‖θ‖ * C2) / τ by ring]
        apply (div_lt_iff₀ hτ_pos).mpr
        have h := (div_lt_iff₀ hε2).mp hτD2_lt
        nlinarith
  have hzu : ∀ t ∈ Icc (0 : ℝ) T, ‖z t - u t‖ < ε / 2 := by
    intro t ht
    exact (h_gronwall_bound t ht).trans_lt (hD2_gronwall_lt t ht)
  have hrnnOutput_z : ∀ t, rnnOutput (z t) = x_bar t := by
    intro t
    simp [hz_def, embedState]
  intro t ht
  have h_output : ‖rnnOutput (u t) - x_bar t‖ < ε / 2 := by
    rw [← hrnnOutput_z t]
    calc
      ‖rnnOutput (u t) - rnnOutput (z t)‖ ≤ ‖u t - z t‖ := by
        have h := norm_rnnOutput_le (u t - z t)
        have heq : rnnOutput (u t - z t) = rnnOutput (u t) - rnnOutput (z t) := by
          ext i
          rfl
        rwa [heq] at h
      _ = ‖z t - u t‖ := norm_sub_rev _ _
      _ < ε / 2 := hzu t ht
  calc
    ‖rnnOutput (u t) - x t‖ ≤ ‖rnnOutput (u t) - x_bar t‖ + ‖x_bar t - x t‖ := by
      have htriangle := norm_add_le (rnnOutput (u t) - x_bar t) (x_bar t - x t)
      have heq : (rnnOutput (u t) - x_bar t) + (x_bar t - x t) = rnnOutput (u t) - x t := by
        abel
      rw [← heq]
      exact htriangle
    _ < ε / 2 + ε / 2 := add_lt_add h_output (hx_bar_approx t ht)
    _ = ε := by ring

/-! ## Theorem 4 (curve approximation) -/

/-- **Theorem 4** (Funahashi & Nakamura 1993): Approximation of curves by RNN outputs.
Left as `sorry` — explicitly skipped per user request. -/
theorem theorem_4_curve_approx : True := by
  sorry

end FunahashiNakamuraRnn
