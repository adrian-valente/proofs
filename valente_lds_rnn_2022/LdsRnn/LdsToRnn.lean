/-
Copyright (c) 2026. All rights reserved.
-/
import LdsRnn.RnnToLds

/-!
# Mapping latent LDS models to linear low-rank RNNs

This file formalizes section 3 of the paper: which latent LDS models can be
converted into linear low-rank RNNs?

* Section 3.2, equation 3.14: the marginal covariance `Σ_t` of the latent state
  obeys the recursion `Σ_{t+1} = A Σ_t Aᵀ + Q`.

* Section 3.2, equations 3.11-3.12: the one-step conditional law of the LDS is
  characterized by the conditional mean matrix `J_t = C A Σ_t Cᵀ (C Σ_t Cᵀ + R)⁻¹`
  and conditional covariance `P_t`.

* Section 3.2, equation 3.16: in the stationary regime `Σ = A Σ Aᵀ + Q` (the
  discrete Lyapunov equation 3.15), the matched RNN has constant recurrence
  weights of rank at most `d`, factored as `J = M Nᵀ` with `M = C` an `n × d`
  matrix; moreover the stationary covariance `C Σ Cᵀ + R` is a fixed point of
  the RNN covariance recursion, so the first-order approximation reproduces the
  one-step marginals of the LDS at stationarity.

* Section 3.3: the key Markovianity criterion is `K_t C = I` for the Kalman
  gain, under which the filtered prediction (equation 3.4) depends on the
  observation history only through the last observation.  When the observation
  noise vanishes (`R = 0`), the Kalman gain is the pseudoinverse `K_t = C⁺`
  (equation A.13), so the criterion holds; the exactly equivalent RNN has
  recurrence matrix `J = C A (CᵀC)⁻¹ Cᵀ` (equation 3.17), factored with `M = C`
  and `Nᵀ = A (CᵀC)⁻¹ Cᵀ`, and noise covariance `P = C Q Cᵀ` (equation 3.18).
-/

namespace LdsRnn

open Matrix

variable {n d : ℕ}

/-! ### The marginal covariance recursion (equation 3.14) -/

/-- The marginal covariance `Σ_t` of the latent state at time `t` (section 3.2):
`Σ_0` is the initial covariance and `Σ_{t+1} = A Σ_t Aᵀ + Q` (equation 3.14). -/
noncomputable def marginalCov (θ : LdsParams n d) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => θ.Sigma0
  | t + 1 => θ.A * marginalCov θ t * θ.Aᵀ + θ.Q

theorem marginalCov_zero (θ : LdsParams n d) : marginalCov θ 0 = θ.Sigma0 := by
  rw [marginalCov]

theorem marginalCov_succ (θ : LdsParams n d) (t : ℕ) :
    marginalCov θ (t+1) = θ.A * marginalCov θ t * θ.Aᵀ + θ.Q := by
  rw [marginalCov]

/-! ### Matching the first-order marginals (section 3.2, equations 3.11-3.16) -/

variable (θ : LdsParams n d)

/-- The one-step conditional mean matrix `J` of the LDS at latent marginal
covariance `Σ` (equation 3.11): `J = C A Σ Cᵀ (C Σ Cᵀ + R)⁻¹`. -/
noncomputable def condMeanAt (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (θ.C * θ.A * Sigma * θ.Cᵀ) * (θ.C * Sigma * θ.Cᵀ + θ.R)⁻¹

/-- The one-step conditional covariance `P` of the LDS at latent marginal
covariance `Σ` (equation 3.12). -/
noncomputable def condCovAt (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  θ.C * (θ.A * Sigma * θ.Aᵀ + θ.Q) * θ.Cᵀ + θ.R
    - (θ.C * θ.A * Sigma * θ.Cᵀ) * (θ.C * Sigma * θ.Cᵀ + θ.R)⁻¹
      * (θ.C * Sigma * θ.Aᵀ * θ.Cᵀ)

/-- Equations 3.11-3.12 at time `t`: the one-step conditionals depend on time
only through the marginal covariance `Σ_t`. -/
noncomputable def condMean (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  condMeanAt θ (marginalCov θ t)

noncomputable def condCov (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  condCovAt θ (marginalCov θ t)

/-- Equation 3.16: in the stationary regime, the matched RNN weights
`J = C A Σ Cᵀ (C Σ Cᵀ + R)⁻¹` factor as `J = M Nᵀ` with `M = C` an `n × d`
matrix and `Nᵀ = A Σ Cᵀ (C Σ Cᵀ + R)⁻¹`, so the rank of the RNN is at most `d`,
the latent dimension of the LDS. -/
theorem matched_factorization (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    ∃ N : Matrix (Fin n) (Fin d) ℝ,
      condMeanAt θ Sigma = θ.C * Nᵀ :=
  ⟨(θ.A * Sigma * θ.Cᵀ * (θ.C * Sigma * θ.Cᵀ + θ.R)⁻¹)ᵀ, by
    rw [condMeanAt, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]⟩

/-- Section 3.2: in the stationary regime `A Σ Aᵀ + Q = Σ` (equation 3.15),
the stationary covariance `S = C Σ Cᵀ + R` of the matched RNN is a fixed point
of the RNN covariance recursion `V ↦ J V Jᵀ + P`, with `J` the matched weights
(equation 3.16) and `P` the matched conditional covariance (equation 3.12):
the first-order RNN approximation reproduces the one-step marginals of the LDS
at stationarity. -/
theorem matched_cov_fixed_point (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma : θ.A * Sigma * θ.Aᵀ + θ.Q = Sigma) (hSigmaSym : Sigmaᵀ = Sigma)
    (hR : θ.Rᵀ = θ.R) (hS : (θ.C * Sigma * θ.Cᵀ + θ.R).det ≠ 0) :
    condMeanAt θ Sigma * (θ.C * Sigma * θ.Cᵀ + θ.R)
        * (condMeanAt θ Sigma)ᵀ + condCovAt θ Sigma
      = θ.C * Sigma * θ.Cᵀ + θ.R := by
  have hSt : (θ.C * Sigma * θ.Cᵀ + θ.R)ᵀ = θ.C * Sigma * θ.Cᵀ + θ.R := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hSigmaSym, hR]
    simp only [Matrix.mul_assoc]
  have hBt : (θ.C * θ.A * Sigma * θ.Cᵀ)ᵀ = θ.C * Sigma * θ.Aᵀ * θ.Cᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hSigmaSym]
    simp only [Matrix.mul_assoc]
  have hJt : (condMeanAt θ Sigma)ᵀ
      = (θ.C * Sigma * θ.Cᵀ + θ.R)⁻¹ * (θ.C * Sigma * θ.Aᵀ * θ.Cᵀ) := by
    rw [condMeanAt, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSt, hBt]
  have hcancel : condMeanAt θ Sigma * (θ.C * Sigma * θ.Cᵀ + θ.R)
      = θ.C * θ.A * Sigma * θ.Cᵀ := by
    rw [condMeanAt,
      Matrix.mul_assoc (θ.C * θ.A * Sigma * θ.Cᵀ) (θ.C * Sigma * θ.Cᵀ + θ.R)⁻¹
        (θ.C * Sigma * θ.Cᵀ + θ.R),
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS), Matrix.mul_one]
  rw [hcancel, hJt,
    ← Matrix.mul_assoc (θ.C * θ.A * Sigma * θ.Cᵀ) (θ.C * Sigma * θ.Cᵀ + θ.R)⁻¹
      (θ.C * Sigma * θ.Aᵀ * θ.Cᵀ),
    condCovAt, hSigma]
  abel

/-! ### The Kalman gain and exact Markovianity when R = 0
(section 3.3 and appendix A, equations 3.4, 3.17, 3.18, A.13) -/

/-- Section 3.3: when the Kalman gain satisfies `K_t C = I`, the filtered
prediction of equation 3.4,
`xhat_{t+1} = A(xhat_t + K_t(y_t - C xhat_t))`, depends on the observation history
only through the last observation `y_t`: the LDS is Markovian. -/
theorem kalman_markov_step {A : Matrix (Fin d) (Fin d) ℝ}
    {K : Matrix (Fin d) (Fin n) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    (hKC : K * C = 1) (xhat : Fin d → ℝ) (y : Fin n → ℝ) :
    A *ᵥ (xhat + K *ᵥ (y - C *ᵥ xhat)) = (A * K) *ᵥ y := by
  rw [Matrix.mulVec_add, mulVec_mulVec, Matrix.mulVec_sub,
    mulVec_mulVec (v := xhat) (M := A * K) (N := C),
    Matrix.mul_assoc A K C, hKC, Matrix.mul_one]
  abel

/-- Recovering the latent state from an exact observation: if `y = C *ᵥ z`
then `C⁺ y = z` (equation A.12). -/
theorem pinv_mulVec_of_eq {C : Matrix (Fin n) (Fin d) ℝ} (hC : (Cᵀ * C).det ≠ 0)
    {u : Fin n → ℝ} {z : Fin d → ℝ} (h : C *ᵥ z = u) : pinv C *ᵥ u = z := by
  rw [← h, mulVec_mulVec, pinv_mul_eq_one hC, Matrix.one_mulVec]

/-- Equation A.13: when the observation noise vanishes (`R = 0`), the Kalman
gain is the pseudoinverse `K_t = C⁺ = (CᵀC)⁻¹Cᵀ`, which satisfies the
Markovianity criterion `K_t C = I` of section 3.3. -/
theorem kalmanGain_rzero {C : Matrix (Fin n) (Fin d) ℝ} (hC : (Cᵀ * C).det ≠ 0) :
    pinv C * C = 1 := pinv_mul_eq_one hC

/-- Section 3.3, equation 3.17: when the observation noise vanishes, the latent
LDS is exactly equivalent to the linear RNN with recurrence matrix
`J = C A (CᵀC)⁻¹ Cᵀ = C A C⁺`: the activity obeys the RNN recursion
`y_{t+1} = J y_t + C w_t`, where `w_t` is the latent dynamics noise, with noise
covariance `P = C Q Cᵀ` (equation 3.18). -/
theorem rzero_rnn_recursion {A : Matrix (Fin d) (Fin d) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {x w : ℕ → Fin d → ℝ} {y : ℕ → Fin n → ℝ}
    (hC : (Cᵀ * C).det ≠ 0) (hx : ∀ t, x (t+1) = A *ᵥ x t + w t)
    (hy : ∀ t, y t = C *ᵥ x t) (t : ℕ) :
    y (t+1) = (C * A * pinv C) *ᵥ y t + C *ᵥ w t := by
  have hx1 : y (t+1) = C *ᵥ (A *ᵥ x t + w t) := by rw [hy, hx]
  rw [hx1, Matrix.mulVec_add, mulVec_mulVec, ← pinv_mulVec_of_eq hC (hy t).symm,
    mulVec_mulVec]

/-- The recurrence matrix of equation 3.17 is low-rank: it factors as
`J = M Nᵀ` with `M = C` an `n × d` matrix and `Nᵀ = A C⁺`. -/
theorem rzero_factorization {A : Matrix (Fin d) (Fin d) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} :
    ∃ N : Matrix (Fin n) (Fin d) ℝ, C * A * pinv C = C * Nᵀ :=
  ⟨(A * pinv C)ᵀ, by rw [Matrix.transpose_transpose, ← Matrix.mul_assoc]⟩

end LdsRnn
