/-
Copyright (c) 2026. All rights reserved.
-/
import LdsRnn.LdsToRnn

/-!
# Markovianity: linear RNNs vs latent LDS models

This file formalizes the central distinction of section 3.1 of the paper: the
observation process of a linear (low-rank) RNN is first-order Markovian, while
that of a generic latent LDS model is not.

Both models generate centered gaussian processes, whose law is determined by
the covariance kernel `K t s = Cov(y_t, y_s)`.  For a centered gaussian
process, conditional independence of `y_{t+1}` and `y_s` given `y_t` (the
first-order Markov property, equation 3.6 of the paper) is equivalent to the
second-order identity

`K (t+1) s = K (t+1) t * (K t t)⁻¹ * K t s`  for all `s ≤ t`,

i.e. to the fact that the linear-regression coefficients of `y_{t+1}` on the
whole history coincide with those on `y_t` alone — this is the form in which
the paper compares the two models (equations 3.10-3.13).  We therefore
formalize the Markov property by this criterion (`LdsRnn.MarkovAt`), prove
that the RNN covariance kernel satisfies it at every time step whatever the
rank of `J` (section 3.1, equation 3.6), and exhibit a concrete
one-dimensional LDS for which the identity fails, so the LDS observation
process is not Markovian in general (section 3.1).
-/

namespace LdsRnn

open Matrix

variable {n d : ℕ}

/-! ### The Markov criterion at the level of covariance kernels -/

/-- One-step Markov property of a centered process with covariance kernel `K`,
in the second-order form of equation 3.6 of the paper: the covariance of
`y_{t+1}` with any earlier activity `y_s` (`s ≤ t`) is obtained by regressing
on `y_t` alone.  For centered gaussian processes this is equivalent to the
conditional independence `P(y_{t+1} | y_t, …, y_0) = P(y_{t+1} | y_t)`. -/
def MarkovAt (K : ℕ → ℕ → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) : Prop :=
  ∀ s : ℕ, s ≤ t → K (t+1) s = K (t+1) t * (K t t)⁻¹ * K t s

/-- The process is first-order Markovian at every time step. -/
def IsMarkov (K : ℕ → ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t, MarkovAt K t

/-! ### The RNN covariance kernel and its Markov property (section 3.1) -/

/-- Marginal covariance `V_t = Var(y_t)` of the linear RNN (equations 2.4-2.5):
`V_0` is the initial covariance and `V_{t+1} = J V_t Jᵀ + P`. -/
noncomputable def rnnVar (J P V0 : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => V0
  | t + 1 => J * rnnVar J P V0 t * Jᵀ + P

theorem rnnVar_zero (J P V0 : Matrix (Fin n) (Fin n) ℝ) :
    rnnVar J P V0 0 = V0 := by rw [rnnVar]

theorem rnnVar_succ (J P V0 : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    rnnVar J P V0 (t+1) = J * rnnVar J P V0 t * Jᵀ + P := by rw [rnnVar]

/-- Cross-covariance `Cov(y_t, y_s)` of the RNN for `s ≤ t`: `J^{t-s} V_s`,
the second-order content of the recursion `y_{t+1} = J y_t + ε_t` with the
fresh noise `ε_t` uncorrelated with the past. -/
noncomputable def rnnCovLE (J P V0 : Matrix (Fin n) (Fin n) ℝ) (t s : ℕ) :
    Matrix (Fin n) (Fin n) ℝ := (J ^ (t - s)) * rnnVar J P V0 s

/-- The covariance kernel of the RNN observation process. -/
noncomputable def rnnCov (J P V0 : Matrix (Fin n) (Fin n) ℝ) (t s : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if s ≤ t then rnnCovLE J P V0 t s else (rnnCovLE J P V0 s t)ᵀ

/-- Section 3.1, equation 3.6 (second-order form): the RNN observation process
is first-order Markovian — the covariance of `y_{t+1}` with the whole history
is mediated by the last observation alone, whatever the rank of `J`. -/
theorem rnn_markov (J P V0 : Matrix (Fin n) (Fin n) ℝ)
    (hV : ∀ t, (rnnVar J P V0 t).det ≠ 0) :
    IsMarkov (rnnCov J P V0) := by
  intro t s hs
  have h1 : t + 1 - s = (t - s) + 1 := by omega
  have h2 : t + 1 - t = 1 := by omega
  have e1 : rnnCov J P V0 (t+1) s = J ^ (t - s + 1) * rnnVar J P V0 s := by
    rw [rnnCov, ite_eq_left (by omega), rnnCovLE, h1]
  have e2 : rnnCov J P V0 (t+1) t = J * rnnVar J P V0 t := by
    rw [rnnCov, ite_eq_left (by omega), rnnCovLE, h2, pow_one]
  have e3 : rnnCov J P V0 t t = rnnVar J P V0 t := by
    rw [rnnCov, ite_eq_left (by omega), rnnCovLE, Nat.sub_self, pow_zero, one_mul]
  have e4 : rnnCov J P V0 t s = J ^ (t - s) * rnnVar J P V0 s := by
    rw [rnnCov, ite_eq_left hs, rnnCovLE]
  rw [e1, e2, e3, e4, pow_succ',
    Matrix.mul_assoc J (rnnVar J P V0 t) (rnnVar J P V0 t)⁻¹,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hV t)), mul_one,
    ← Matrix.mul_assoc J (J ^ (t - s)) (rnnVar J P V0 s)]

/-! ### The LDS covariance kernel and a non-Markovian example (section 3.1) -/

/-- Cross-covariance `Cov(y_t, y_s)` of the LDS observation process for
`s ≤ t`: `C A^{t-s} Σ_s Cᵀ`, plus the observation noise covariance `R` on the
diagonal. -/
noncomputable def ldsCovLE (θ : LdsParams n d) (t s : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  θ.C * θ.A ^ (t - s) * marginalCov θ s * θ.Cᵀ + (if s = t then θ.R else 0)

/-- The covariance kernel of the LDS observation process. -/
noncomputable def ldsCov (θ : LdsParams n d) (t s : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if s ≤ t then ldsCovLE θ t s else (ldsCovLE θ s t)ᵀ

/-! ### A one-dimensional non-Markovian LDS (section 3.1, Figure 2a) -/

/-- A one-dimensional stationary latent LDS: `A = 1/2`, `C = 1`, `Q = 3/4`,
`R = 1`, `Σ_0 = 1`; the latent marginal covariance is stationary at `Σ = 1`
(section 3.2, equation 3.15). -/
noncomputable def scalarTheta : LdsParams 1 1 where
  A := Matrix.of fun _ _ => (1/2 : ℝ)
  C := Matrix.of fun _ _ => (1 : ℝ)
  Q := Matrix.of fun _ _ => (3/4 : ℝ)
  R := Matrix.of fun _ _ => (1 : ℝ)
  Sigma0 := Matrix.of fun _ _ => (1 : ℝ)

theorem scalarTheta_A (i j : Fin 1) : scalarTheta.A i j = (1/2 : ℝ) := rfl

theorem scalarTheta_C (i j : Fin 1) : scalarTheta.C i j = 1 := rfl

theorem scalarTheta_Q (i j : Fin 1) : scalarTheta.Q i j = (3/4 : ℝ) := rfl

theorem scalarTheta_R (i j : Fin 1) : scalarTheta.R i j = 1 := rfl

theorem marginalCov_scalar (t : ℕ) : marginalCov scalarTheta t = 1 := by
  induction t with
  | zero =>
    rw [marginalCov_zero]
    ext i j
    rw [Subsingleton.elim i j]
    simp [scalarTheta, Matrix.of_apply, Matrix.one_apply]
  | succ t ih =>
    rw [marginalCov_succ, ih]
    ext i j
    rw [Subsingleton.elim i j]
    simp [scalarTheta_A, scalarTheta_C, scalarTheta_Q, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, Finset.univ_unique,
      Fin.default_eq_zero]
    norm_num

theorem scalarTheta_pow (k : ℕ) : (scalarTheta.A ^ k) 0 0 = (1/2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ih, pow_succ]
    simp [scalarTheta_A]

theorem ldsCovLE_scalar_lt {t s : ℕ} (h : s < t) :
    ldsCovLE scalarTheta t s 0 0 = (1/2 : ℝ) ^ (t - s) := by
  rw [ldsCovLE, ite_eq_right (by omega)]
  simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, scalarTheta_A, scalarTheta_C,
    marginalCov_scalar, scalarTheta_pow]

theorem ldsCovLE_scalar_self (t : ℕ) : ldsCovLE scalarTheta t t 0 0 = 2 := by
  rw [ldsCovLE, ite_eq_left rfl]
  simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, scalarTheta_A, scalarTheta_C,
    scalarTheta_R, marginalCov_scalar, scalarTheta_pow]
  norm_num

/-- Section 3.1: the latent LDS model is not Markovian in general.  For the
one-dimensional stationary LDS `scalarTheta`, the covariance identity
characterizing one-step conditional independence fails at `t = 1`, `s = 0`:
`Cov(y_2, y_0) = 1/4`, while Markovianity would force
`Cov(y_2, y_1) Var(y_1)⁻¹ Cov(y_1, y_0) = 1/8`.  The earlier observation `y_0`
thus carries information about `y_2` beyond `y_1`, and no low-rank RNN
reproduces the LDS statistics exactly (cf. Figure 2a of the paper). -/
theorem lds_not_markov : ¬ IsMarkov (ldsCov scalarTheta) := by
  intro h
  have h20 : ldsCov scalarTheta 2 0 0 0 = 1/4 := by
    rw [ldsCov, ite_eq_left (by omega), ldsCovLE_scalar_lt (by omega)]
    norm_num
  have h21 : ldsCov scalarTheta 2 1 0 0 = 1/2 := by
    rw [ldsCov, ite_eq_left (by omega), ldsCovLE_scalar_lt (by omega)]
    norm_num
  have h11 : ldsCov scalarTheta 1 1 0 0 = 2 := by
    rw [ldsCov, ite_eq_left (by omega), ldsCovLE_scalar_self]
  have h10 : ldsCov scalarTheta 1 0 0 0 = 1/2 := by
    rw [ldsCov, ite_eq_left (by omega), ldsCovLE_scalar_lt (by omega)]
    norm_num
  have hdet : (ldsCov scalarTheta 1 1).det ≠ 0 := by
    rw [Matrix.det_fin_one, h11]
    norm_num
  have hKinv : ((ldsCov scalarTheta 1 1)⁻¹) 0 0 = 1/2 := by
    have h2 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0)
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet))
    rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, h11, Matrix.one_apply, ite_eq_left rfl] at h2
    linarith
  have hgoal := h 1 0 (by omega)
  have h3 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) hgoal
  rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.mul_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, h20, h21, h10, hKinv] at h3
  norm_num at h3

end LdsRnn
