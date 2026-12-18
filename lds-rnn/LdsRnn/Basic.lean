/-
Copyright (c) 2026. All rights reserved.
-/
import Mathlib

/-!
# Latent LDS models and low-rank linear RNNs: basic definitions

This file formalizes the two model classes of

* Adrian Valente, Srdjan Ostojic, Jonathan W. Pillow,
  *Probing the Relationship Between Latent Linear Dynamical Systems and
  Low-Rank Recurrent Neural Network Models*, Neural Computation 34 (2022).

Section 2 of the paper introduces:

* the **latent linear dynamical system (LDS) model** (equations 2.1-2.3), a latent
  variable `x_t ∈ ℝ^d` with linear dynamics `x_{t+1} = A x_t + w_t` and gaussian
  noise, observed through `y_t = C x_t + v_t`;
* the **low-rank linear RNN** (equations 2.4-2.6), an autoregressive model
  `y_{t+1} = J y_t + ε_t` whose recurrence matrix factors as `J = M * Nᵀ` with
  `M`, `N` of shape `n × r`.

We work with real finite-dimensional vectors represented as functions
`Fin n → ℝ` and matrices as `Matrix (Fin n) (Fin m) ℝ`.  The probabilistic
content of the models is carried by their second-order statistics (covariance
matrices); see `LdsRnn.Markov` for the corresponding conditional-independence
statements, which for centered gaussian processes are equivalent to the
conditional independence of the full distributions.
-/

namespace LdsRnn

open Matrix

variable {n d r : ℕ}

/-- Parameters of a latent linear dynamical system (LDS), paper equations 2.1-2.3.
`A` is the latent dynamics matrix, `C` the `n × d` observation matrix, `Q` and `R`
the latent and observation noise covariances, and `Sigma0` the covariance of the
initial latent state. -/
structure LdsParams (n d : ℕ) where
  /-- Latent dynamics matrix (equation 2.1). -/
  A : Matrix (Fin d) (Fin d) ℝ
  /-- Observation (emissions) matrix (equation 2.2). -/
  C : Matrix (Fin n) (Fin d) ℝ
  /-- Latent dynamics noise covariance (equation 2.1). -/
  Q : Matrix (Fin d) (Fin d) ℝ
  /-- Observation noise covariance (equation 2.2). -/
  R : Matrix (Fin n) (Fin n) ℝ
  /-- Initial latent covariance (equation 2.3). -/
  Sigma0 : Matrix (Fin d) (Fin d) ℝ

/-- Parameters of a linear RNN of recurrent rank `r`, paper equations 2.4-2.6.
The recurrence matrix is the factorized matrix `J = M * Nᵀ`; `P` is the noise
covariance and `V0` the covariance of the initial activity. -/
structure RnnParams (n r : ℕ) where
  /-- Left factor of the recurrence matrix (equation 2.6). -/
  M : Matrix (Fin n) (Fin r) ℝ
  /-- Right factor of the recurrence matrix (equation 2.6). -/
  N : Matrix (Fin n) (Fin r) ℝ
  /-- Recurrent noise covariance (equation 2.4). -/
  P : Matrix (Fin n) (Fin n) ℝ
  /-- Initial activity covariance (equation 2.5). -/
  V0 : Matrix (Fin n) (Fin n) ℝ

/-- The recurrence matrix of a low-rank RNN: the factorization `J = M * Nᵀ`
of equation 2.6. -/
def RnnParams.J (p : RnnParams n r) : Matrix (Fin n) (Fin n) ℝ := p.M * p.Nᵀ

/-- The Moore-Penrose-style pseudoinverse of a matrix with full column rank,
`M⁺ = (MᵀM)⁻¹Mᵀ`, as used in equations 4.2 and A.13 of the paper.  Well defined
whenever `Mᵀ * M` is invertible, i.e. whenever the columns of `M` are linearly
independent. -/
noncomputable def pinv (M : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin k) (Fin m) ℝ :=
  (Mᵀ * M)⁻¹ * Mᵀ

/-- The defining property of the pseudoinverse used in the paper:
`M⁺ M = I` for `M` of full column rank (used in equations 4.3 and A.12). -/
theorem pinv_mul_eq_one {M : Matrix (Fin m) (Fin k) ℝ} (hM : (Mᵀ * M).det ≠ 0) :
    pinv M * M = 1 := by
  unfold pinv
  rw [Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM)

end LdsRnn
