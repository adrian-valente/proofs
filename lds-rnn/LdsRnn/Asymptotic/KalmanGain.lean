/-
Copyright (c) 2026. All rights reserved.
-/
import Mathlib

/-!
# The steady-state Kalman gain and the large-population identity (Appendix B)

Deterministic core of Appendix B of "Probing the Relationship Between Latent Linear
Dynamical Systems and Low-Rank Recurrent Neural Network Models" (Valente, Ostojic &
Pillow, Neural Computation 34 (2022)).

At stationarity, in whitened coordinates (`V = 1`, `R = 1`; the invariance of these
statements under the corresponding change of basis is proved in
`LdsRnn.Asymptotic.Whitening`), the steady-state Kalman gain of eq. (A.9)
specializes to eq. (B.1) (`kalmanGain_one_mulC`) and satisfies the *exact* identity
`K * C = 1 - (1 + CᵀC)⁻¹` (`kalmanGain_mulC_eq`), of which the appendix's
asymptotic statement `K_t C = I + O(1/√n)` is the quantitative shadow.

Under a uniform-coercivity hypothesis on `C` with constant `μ ≥ 0`
(`∀ v, μ * (v ⬝ᵥ v) ≤ (C *ᵥ v) ⬝ᵥ (C *ᵥ v)`, the deterministic counterpart of the
random-matrix lower bound `λ_min(CᵀC) ≥ μ`, cf. Wainwright, *High-Dimensional
Statistics*, Thm 6.1, used in the second proof of Appendix B), `(1 + CᵀC)⁻¹`
tends to zero in quadratic form as `μ → ∞`, so `K * C → I`:

* `le_dot_inv` — the quadratic-form bound for `X = (1 + CᵀC)⁻¹`;
* `kalmanGain_mulC_dot_le` — the same bound in Kalman-gain form;
* `tendsto_invCtC_dot`, `tendsto_kalmanGain_mulC_dot` — the asymptotic statements
  for a sequence of observation matrices with coercivity constants tending to ∞.
-/

open Matrix
open scoped Topology

namespace LdsRnn.Asymptotic

/-! ### Dot products -/

section Dots

variable {m : ℕ}

theorem dotProduct_self_nonneg (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem dotProduct_self_pos {v : Fin m → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  by_contra hcon
  have hle : (v ⬝ᵥ v) ≤ 0 := le_of_not_gt hcon
  have heq : (v ⬝ᵥ v) = ∑ i ∈ Finset.univ, v i * v i := rfl
  have hnn : 0 ≤ ∑ i ∈ Finset.univ, v i * v i :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have h0 : ∑ i ∈ Finset.univ, v i * v i = 0 := le_antisymm (heq.trans_le hle) hnn
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (v i)).1 h0
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon2
    push_neg at hcon2
    exact hv (funext hcon2)
  have h2 := h1 i (Finset.mem_univ i)
  rw [mul_self_eq_zero] at h2
  exact hi h2

end Dots

/-! ### Invertibility of `1 + CᵀC` and Woodbury's identity -/

section Inverses

variable {n d : ℕ}

/-- `vᵀ CᵀC w = ⟨Cv, Cw⟩`. -/
theorem dot_mulVec_CtC (C : Matrix (Fin n) (Fin d) ℝ) (v w : Fin d → ℝ) :
    v ⬝ᵥ ((Cᵀ * C) *ᵥ w) = (C *ᵥ v) ⬝ᵥ (C *ᵥ w) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose C v]

/-- `vᵀ(1 + CᵀC)v = vᵀv + ‖Cv‖²`. -/
theorem dot_add_CtC_mulVec (C : Matrix (Fin n) (Fin d) ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ ((1 + Cᵀ * C) *ᵥ v) = v ⬝ᵥ v + (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, dot_mulVec_CtC]

/-- `1 + CᵀC` is nonsingular. -/
theorem det_add_CtC_ne_zero (C : Matrix (Fin n) (Fin d) ℝ) :
    (1 + Cᵀ * C).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hvC⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h
  have hvC' : v + (Cᵀ * C) *ᵥ v = 0 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hvC; exact hvC
  have hSv : (Cᵀ * C) *ᵥ v = -v :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hvC')
  have hdd : v ⬝ᵥ v = -(v ⬝ᵥ ((Cᵀ * C) *ᵥ v)) := by
    rw [hSv, dotProduct_neg, neg_neg]
  have hpos : 0 < v ⬝ᵥ v := dotProduct_self_pos hv
  have hnn : 0 ≤ (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := dotProduct_self_nonneg _
  rw [dot_mulVec_CtC] at hdd
  rw [hdd] at hpos
  linarith

/-- Woodbury's matrix inversion lemma for `I + C * Cᵀ` (the matrix-inversion-lemma
step of Appendix B). -/
theorem inv_I_add_CCt (C : Matrix (Fin n) (Fin d) ℝ) :
    (1 + C * Cᵀ)⁻¹ = 1 - C * (1 + Cᵀ * C)⁻¹ * Cᵀ := by
  have hunit : IsUnit (1 + Cᵀ * C).det := isUnit_iff_ne_zero.mpr (det_add_CtC_ne_zero C)
  have hunitCC : IsUnit (1 + C * Cᵀ).det := by
    refine isUnit_iff_ne_zero.mpr ?_
    simpa only [Matrix.transpose_transpose] using det_add_CtC_ne_zero Cᵀ
  set S : Matrix (Fin d) (Fin d) ℝ := Cᵀ * C with hS
  set X : Matrix (Fin d) (Fin d) ℝ := (1 + S)⁻¹ with hX
  have hSX : S * X = 1 - X := by
    have h1 : (1 + S) * X = 1 := Matrix.mul_nonsing_inv _ hunit
    rw [Matrix.add_mul, Matrix.one_mul, add_comm X (S * X)] at h1
    exact eq_sub_of_add_eq h1
  have hXS : X * S = 1 - X := by
    have h1 : X * (1 + S) = 1 := Matrix.nonsing_inv_mul _ hunit
    rw [Matrix.mul_add, Matrix.mul_one, add_comm X (X * S)] at h1
    exact eq_sub_of_add_eq h1
  have key : (C * Cᵀ) * (C * X * Cᵀ) = C * Cᵀ - C * X * Cᵀ := by
    rw [← Matrix.mul_assoc (C * Cᵀ) (C * X) Cᵀ, ← Matrix.mul_assoc (C * Cᵀ) C X,
      Matrix.mul_assoc C Cᵀ C, ← hS, Matrix.mul_assoc C S X, hSX, Matrix.mul_sub,
      Matrix.mul_one, Matrix.sub_mul]
  have h1 : (1 + C * Cᵀ) * (1 - C * X * Cᵀ) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_sub (C * Cᵀ) 1 (C * X * Cᵀ), Matrix.one_mul,
      Matrix.mul_one, key]
    abel
  have hinv : (1 + C * Cᵀ)⁻¹ = 1 - C * X * Cᵀ := by
    have h2 := Matrix.nonsing_inv_mul (1 + C * Cᵀ) hunitCC
    calc (1 + C * Cᵀ)⁻¹
        = (1 + C * Cᵀ)⁻¹ * 1 := (mul_one _).symm
      _ = (1 + C * Cᵀ)⁻¹ * ((1 + C * Cᵀ) * (1 - C * X * Cᵀ)) := by rw [h1]
      _ = (1 + C * Cᵀ)⁻¹ * (1 + C * Cᵀ) * (1 - C * X * Cᵀ) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (1 - C * X * Cᵀ) := by rw [h2]
      _ = 1 - C * X * Cᵀ := one_mul _
  rw [hinv]

end Inverses

/-! ### The steady-state Kalman gain (eq. (A.9)) and eq. (B.1) -/

section KalmanGain

variable {n d : ℕ}

/-- The steady-state Kalman gain of eq. (A.9): `K = V Cᵀ (C V Cᵀ + R)⁻¹`. -/
noncomputable def kalmanGain (V : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ :=
  V * Cᵀ * (C * V * Cᵀ + R)⁻¹

/-- Eq. (B.1): with whitened conditional covariance `V = 1` and observation covariance
`R = 1`, the steady-state Kalman gain satisfies `K * C = Cᵀ(1 + CCᵀ)⁻¹C`. -/
theorem kalmanGain_one_mulC (C : Matrix (Fin n) (Fin d) ℝ) :
    kalmanGain (1 : Matrix (Fin d) (Fin d) ℝ) C (1 : Matrix (Fin n) (Fin n) ℝ) * C
      = Cᵀ * (1 + C * Cᵀ)⁻¹ * C := by
  simp only [kalmanGain, Matrix.mul_one, Matrix.one_mul]
  rw [add_comm (C * Cᵀ) 1]

/-- **Appendix B.** In whitened stationary coordinates the steady-state Kalman gain
satisfies the exact identity `K * C = 1 - (1 + CᵀC)⁻¹`; the appendix's asymptotic
statement `K_t C = I + O(1/√n)` is its quantitative shadow. -/
theorem kalmanGain_mulC_eq (C : Matrix (Fin n) (Fin d) ℝ) :
    kalmanGain (1 : Matrix (Fin d) (Fin d) ℝ) C (1 : Matrix (Fin n) (Fin n) ℝ) * C
      = 1 - (1 + Cᵀ * C)⁻¹ := by
  set S : Matrix (Fin d) (Fin d) ℝ := Cᵀ * C with hS
  have hunit : IsUnit (1 + S).det := isUnit_iff_ne_zero.mpr (det_add_CtC_ne_zero C)
  set X : Matrix (Fin d) (Fin d) ℝ := (1 + S)⁻¹ with hX
  have hSX : S * X = 1 - X := by
    have h1 : (1 + S) * X = 1 := Matrix.mul_nonsing_inv _ hunit
    rw [Matrix.add_mul, Matrix.one_mul, add_comm X (S * X)] at h1
    exact eq_sub_of_add_eq h1
  have hXS : X * S = 1 - X := by
    have h1 : X * (1 + S) = 1 := Matrix.nonsing_inv_mul _ hunit
    rw [Matrix.mul_add, Matrix.mul_one, add_comm X (X * S)] at h1
    exact eq_sub_of_add_eq h1
  have t : Cᵀ * (C * X * Cᵀ) * C = S * (X * S) := by
    rw [← Matrix.mul_assoc Cᵀ (C * X) Cᵀ, ← Matrix.mul_assoc Cᵀ C X, ← hS,
      Matrix.mul_assoc S X Cᵀ, Matrix.mul_assoc S (X * Cᵀ) C,
      Matrix.mul_assoc X Cᵀ C, ← hS]
  rw [kalmanGain_one_mulC C, inv_I_add_CCt C, ← hS, ← hX]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← hS, t,
    ← Matrix.mul_assoc S X S, hSX, Matrix.sub_mul, Matrix.one_mul, hXS]
  abel

/-! ### The coercivity bound and the asymptotics -/

/-- **Key bound of Appendix B.** If `C` is uniformly coercive with constant `μ ≥ 0`
(deterministic counterpart of `λ_min(CᵀC) ≥ μ`), then `X = (1 + CᵀC)⁻¹` satisfies
`(1 + μ) * ⟨Xv, v⟩ ≤ ⟨v, v⟩` and `0 ≤ ⟨Xv, v⟩` for every `v`. -/
theorem le_dot_inv (C : Matrix (Fin n) (Fin d) ℝ) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ v, μ * (v ⬝ᵥ v) ≤ (C *ᵥ v) ⬝ᵥ (C *ᵥ v)) (v : Fin d → ℝ) :
    (1 + μ) * dotProduct ((1 + Cᵀ * C)⁻¹ *ᵥ v) v ≤ v ⬝ᵥ v ∧
      0 ≤ dotProduct ((1 + Cᵀ * C)⁻¹ *ᵥ v) v := by
  set S : Matrix (Fin d) (Fin d) ℝ := Cᵀ * C with hS
  have hunit : IsUnit (1 + S).det := isUnit_iff_ne_zero.mpr (det_add_CtC_ne_zero C)
  set w := (1 + S)⁻¹ *ᵥ v with hw
  have hBw : (1 + S) *ᵥ w = v := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hvS : v = w + S *ᵥ w := by
    rw [← hBw, Matrix.add_mulVec, Matrix.one_mulVec]
  set u := S *ᵥ w - μ • w with hu
  have hSdef : S *ᵥ w = μ • w + u := by rw [hu]; abel
  have hv2 : v = (1 + μ) • w + u := by
    rw [hvS, hSdef, add_smul, one_smul]
    abel
  have hdotSw : ∀ x : Fin d → ℝ, x ⬝ᵥ (S *ᵥ x) = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    intro x
    rw [hS]
    exact dot_mulVec_CtC C x x
  have hwu : 0 ≤ dotProduct w u := by
    rw [hu, dotProduct_sub, dotProduct_smul, smul_eq_mul, hdotSw]
    have h := hμ w
    linarith
  have huu : 0 ≤ dotProduct u u := dotProduct_self_nonneg u
  have e2 : dotProduct v u = (1 + μ) * dotProduct w u + dotProduct u u := by
    conv_lhs => rw [hv2]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have key1 : v ⬝ᵥ v = (1 + μ) * dotProduct w v + dotProduct v u := by
    rw [hv2]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_comm]
    ring
  constructor
  · rw [key1, e2]
    exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (by linarith) hwu) huu)
  · rw [hv2, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by linarith) (dotProduct_self_nonneg w)) hwu

/-- Corollary of `le_dot_inv`: in whitened stationary coordinates the steady-state
Kalman gain agrees with the identity up to a quadratic error of size `1 / (1 + μ)`. -/
theorem kalmanGain_mulC_dot_le (C : Matrix (Fin n) (Fin d) ℝ) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ v, μ * (v ⬝ᵥ v) ≤ (C *ᵥ v) ⬝ᵥ (C *ᵥ v)) (v : Fin d → ℝ) :
    (μ / (1 + μ)) * (v ⬝ᵥ v)
      ≤ dotProduct ((kalmanGain (1 : Matrix (Fin d) (Fin d) ℝ) C
          (1 : Matrix (Fin n) (Fin n) ℝ) * C) *ᵥ v) v ∧
      dotProduct ((kalmanGain (1 : Matrix (Fin d) (Fin d) ℝ) C
          (1 : Matrix (Fin n) (Fin n) ℝ) * C) *ᵥ v) v ≤ v ⬝ᵥ v := by
  have hKCE : (kalmanGain (1 : Matrix (Fin d) (Fin d) ℝ) C
      (1 : Matrix (Fin n) (Fin n) ℝ) * C) = (1 : Matrix (Fin d) (Fin d) ℝ) -
      (1 + Cᵀ * C)⁻¹ := kalmanGain_mulC_eq C
  rw [hKCE, Matrix.sub_mulVec, Matrix.one_mulVec, sub_dotProduct]
  have h1 := (le_dot_inv C hμ0 hμ v).1
  have h2 := (le_dot_inv C hμ0 hμ v).2
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0:ℝ) < 1 + μ),
      sub_mul, mul_comm (v ⬝ᵥ v) (1 + μ), add_mul]
    have h1' : dotProduct ((1 + Cᵀ * C)⁻¹ *ᵥ v) v * (1 + μ) ≤ v ⬝ᵥ v := by
      rw [mul_comm]
      exact h1
    linarith [h1', h2]
  · linarith

/-- Adding a constant preserves tending to `atTop`. -/
theorem tendsto_const_add_atTop {f : ℕ → ℝ} (h : Filter.Tendsto f Filter.atTop
    Filter.atTop) (c : ℝ) :
    Filter.Tendsto (fun n => c + f n) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  have h' := Filter.tendsto_atTop.1 h (b - c)
  filter_upwards [h'] with n hn
  linarith

/-- **Appendix B, deterministic asymptotics.** For a sequence of observation matrices
`C n : Matrix (Fin (f n)) (Fin d) ℝ`, uniformly coercive with constants `μn n`
tending to ∞, the quadratic error term `(1 + CₙᵀCₙ)⁻¹` tends to zero: the LDS is
asymptotically Markovian. -/
theorem tendsto_invCtC_dot {d : ℕ} (f : ℕ → ℕ)
    (C : ∀ n, Matrix (Fin (f n)) (Fin d) ℝ)
    {μn : ℕ → ℝ} (hμ0 : ∀ n, 0 ≤ μn n)
    (hcoerc : ∀ (n : ℕ) (v : Fin d → ℝ),
      μn n * (v ⬝ᵥ v) ≤ (C n *ᵥ v) ⬝ᵥ (C n *ᵥ v))
    (hμt : Filter.Tendsto μn Filter.atTop Filter.atTop)
    (v : Fin d → ℝ) :
    Filter.Tendsto (fun n : ℕ => dotProduct ((1 + (C n)ᵀ * C n)⁻¹ *ᵥ v) v)
      Filter.atTop (𝓝 0) := by
  have hpos : ∀ n : ℕ, 0 < 1 + μn n := fun n => by linarith [hμ0 n]
  have h1 : ∀ n : ℕ,
      (1 + μn n) * dotProduct ((1 + (C n)ᵀ * C n)⁻¹ *ᵥ v) v ≤ v ⬝ᵥ v := fun n =>
    (le_dot_inv (C n) (hμ0 n) (fun w => hcoerc n w) v).1
  have hge : ∀ n : ℕ, 0 ≤ dotProduct ((1 + (C n)ᵀ * C n)⁻¹ *ᵥ v) v := fun n =>
    (le_dot_inv (C n) (hμ0 n) (fun w => hcoerc n w) v).2
  have hle : ∀ n : ℕ,
      dotProduct ((1 + (C n)ᵀ * C n)⁻¹ *ᵥ v) v ≤ (v ⬝ᵥ v) / (1 + μn n) := fun n => by
    rw [le_div_iff₀ (hpos n), mul_comm]
    exact h1 n
  have htop : Filter.Tendsto (fun n : ℕ => (v ⬝ᵥ v) / (1 + μn n)) Filter.atTop
      (𝓝 0) := by
    refine Filter.Tendsto.div_atTop tendsto_const_nhds ?_
    exact tendsto_const_add_atTop hμt 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop hge hle

set_option maxHeartbeats 1200000 in
/-- **Appendix B, asymptotics in Kalman-gain form: `K_t C → I`.** -/
theorem tendsto_kalmanGain_mulC_dot {d : ℕ} (f : ℕ → ℕ)
    (C : ∀ n, Matrix (Fin (f n)) (Fin d) ℝ) {μn : ℕ → ℝ} (hμ0 : ∀ n, 0 ≤ μn n)
    (hcoerc : ∀ (n : ℕ) (v : Fin d → ℝ),
      μn n * (v ⬝ᵥ v) ≤ (C n *ᵥ v) ⬝ᵥ (C n *ᵥ v))
    (hμt : Filter.Tendsto μn Filter.atTop Filter.atTop)
    (v : Fin d → ℝ) :
    Filter.Tendsto
      (fun n : ℕ => dotProduct
        ((kalmanGain (1 : Matrix (Fin d) (Fin d) ℝ) (C n)
          (1 : Matrix (Fin (f n)) (Fin (f n)) ℝ) * C n) *ᵥ v) v)
      Filter.atTop (𝓝 (v ⬝ᵥ v)) := by
  have hKCE (n : ℕ) : (kalmanGain (1 : Matrix (Fin d) (Fin d) ℝ) (C n)
      (1 : Matrix (Fin (f n)) (Fin (f n)) ℝ) * C n) =
      (1 : Matrix (Fin d) (Fin d) ℝ) - (1 + (C n)ᵀ * C n)⁻¹ := kalmanGain_mulC_eq (C n)
  have main : ∀ n : ℕ,
      dotProduct ((kalmanGain (1 : Matrix (Fin d) (Fin d) ℝ) (C n)
        (1 : Matrix (Fin (f n)) (Fin (f n)) ℝ) * C n) *ᵥ v) v
        = v ⬝ᵥ v - dotProduct ((1 + (C n)ᵀ * C n)⁻¹ *ᵥ v) v := by
    intro n
    rw [hKCE n, Matrix.sub_mulVec, Matrix.one_mulVec, sub_dotProduct]
  have h1 : Filter.Tendsto (fun _ : ℕ => (v ⬝ᵥ v : ℝ)) Filter.atTop
      (𝓝 (v ⬝ᵥ v)) := tendsto_const_nhds
  have h3 := h1.sub (tendsto_invCtC_dot f C hμ0 hcoerc hμt v)
  rw [sub_zero] at h3
  exact h3.congr' (Filter.Eventually.of_forall fun n => (main n).symm)

end KalmanGain

end LdsRnn.Asymptotic
