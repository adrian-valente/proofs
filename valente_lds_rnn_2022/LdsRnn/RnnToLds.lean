/-
Copyright (c) 2026. All rights reserved.
-/
import LdsRnn.Basic

/-!
# Mapping low-rank linear RNNs onto latent LDS models

This file formalizes section 4 and appendix C of the paper: every low-rank
linear RNN can be converted into a latent LDS model.

* Section 4, equations 4.1-4.4: in the noise-free case `y_{t+1} = M Nᵀ y_t`, the
  activity is confined, from time `1` on, to the `r`-dimensional column space of
  `M`, and the latent state `x_t = M⁺ y_t` obeys `x_{t+1} = (NᵀM) x_t`.

* Appendix C: in the presence of noise, the latent space is extended to the
  subspace `F` spanned by the columns of `M` and `N`, of dimension `d` with
  `r ≤ d ≤ 2r`.  With `C` an orthonormal basis of `F`, the latent state
  `x_t = Cᵀ y_t` obeys `x_{t+1} = (CᵀJC) x_t + Cᵀ ε_t` (equation 4.6), the
  observation noise is `v_{t+1} = (I - CCᵀ) ε_t`, and if the noise covariance
  `P` maps `F` into itself the noise covariance decomposes as
  `P = (CCᵀ) P (CCᵀ) + (I - CCᵀ) P (I - CCᵀ)`, i.e. `P = C Q Cᵀ + R` with
  `Q = Cᵀ P C` the latent noise covariance and `R = P - CCᵀPCCᵀ` the observation
  noise covariance.
-/

namespace LdsRnn

open Matrix

variable {n d r : ℕ}

/-! ### The deterministic mapping (section 4, equations 4.1-4.4) -/

section Deterministic

variable {M N : Matrix (Fin n) (Fin r) ℝ} {y : ℕ → Fin n → ℝ}

/-- The latent state of the deterministic mapping, equation 4.2: `x_t = M⁺ y_t`. -/
noncomputable def detLatent (M : Matrix (Fin n) (Fin r) ℝ) (y : ℕ → Fin n → ℝ) (t : ℕ) :
    Fin r → ℝ := pinv M *ᵥ y t

/-- Recovering the latent coordinates of an RNN activity vector: if
`y = (M * Nᵀ) *ᵥ v` then `M⁺ y = Nᵀ *ᵥ v`. -/
theorem pinv_mulVec_rec {M N : Matrix (Fin n) (Fin r) ℝ} (hM : (Mᵀ * M).det ≠ 0)
    (v : Fin n → ℝ) : pinv M *ᵥ ((M * Nᵀ) *ᵥ v) = Nᵀ *ᵥ v := by
  rw [mulVec_mulVec, ← Matrix.mul_assoc, pinv_mul_eq_one hM, Matrix.one_mul]

/-- Equation 4.3: from time `1` on, the activity of a noise-free low-rank RNN
lies in the column space of `M` and is recovered from the latent state. -/
theorem y_succ_eq (hM : (Mᵀ * M).det ≠ 0) (hy : ∀ t, y (t+1) = (M * Nᵀ) *ᵥ y t)
    (t : ℕ) : y (t+1) = M *ᵥ detLatent M y (t+1) := by
  have h1 : detLatent M y (t+1) = Nᵀ *ᵥ y t := by
    show pinv M *ᵥ y (t+1) = _
    rw [hy t]
    exact pinv_mulVec_rec hM (y t)
  rw [h1, mulVec_mulVec]
  exact hy t

/-- Equation 4.4: the latent state of a noise-free low-rank RNN obeys linear
dynamics with recurrence matrix `A = NᵀM`. -/
theorem det_latent_step (hM : (Mᵀ * M).det ≠ 0) (hy : ∀ t, y (t+1) = (M * Nᵀ) *ᵥ y t)
    (t : ℕ) : detLatent M y (t+2) = (Nᵀ * M) *ᵥ detLatent M y (t+1) := by
  show pinv M *ᵥ y (t+2) = (Nᵀ * M) *ᵥ detLatent M y (t+1)
  rw [hy (t+1), pinv_mulVec_rec hM, y_succ_eq hM hy t, mulVec_mulVec]

/-- Equations 4.3-4.4 combined: for a noise-free low-rank RNN, the latent state
`x_t = M⁺ y_t` obeys `x_{t+1} = A x_t` with `A = NᵀM`, and the activity is
recovered as `y_{t+1} = M x_{t+1}`: an LDS with latent dimension `r`. -/
theorem det_mapping (hM : (Mᵀ * M).det ≠ 0) (hy : ∀ t, y (t+1) = (M * Nᵀ) *ᵥ y t)
    (t : ℕ) :
    y (t+1) = M *ᵥ detLatent M y (t+1) ∧
    detLatent M y (t+2) = (Nᵀ * M) *ᵥ detLatent M y (t+1) :=
  ⟨y_succ_eq hM hy t, det_latent_step hM hy t⟩

end Deterministic

/-! ### Basic facts about the orthogonal projector `CCᵀ` (appendix C) -/

section Projector

variable {C : Matrix (Fin n) (Fin r) ℝ}

/-- The projector fixes the columns of `C`: `CCᵀC = C`. -/
theorem projC_mul (hC : Cᵀ * C = 1) : C * Cᵀ * C = C := by
  rw [Matrix.mul_assoc C Cᵀ C, hC, Matrix.mul_one]

/-- The transpose identity: `Cᵀ (CCᵀ) = Cᵀ`. -/
theorem Ct_mul_proj (hC : Cᵀ * C = 1) : Cᵀ * (C * Cᵀ) = Cᵀ := by
  rw [← Matrix.mul_assoc Cᵀ C Cᵀ, hC, Matrix.one_mul]

/-- The projector is idempotent: `CCᵀCCᵀ = CCᵀ`. -/
theorem proj_mul_self (hC : Cᵀ * C = 1) : C * Cᵀ * (C * Cᵀ) = C * Cᵀ := by
  rw [← Matrix.mul_assoc (C * Cᵀ) C Cᵀ, projC_mul hC]

/-- The projector annihilates the columns of `C` from the left:
`(I - CCᵀ) C = 0`. -/
theorem one_sub_proj_mul_C (hC : Cᵀ * C = 1) : (1 - C * Cᵀ) * C = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, projC_mul hC, sub_self]

/-- The projector annihilates the rows of `C` from the right:
`Cᵀ (I - CCᵀ) = 0`. -/
theorem Ct_mul_one_sub_proj (hC : Cᵀ * C = 1) : Cᵀ * (1 - C * Cᵀ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, Ct_mul_proj hC, sub_self]

/-- The projector is self-adjoint (symmetric). -/
theorem proj_transpose (C : Matrix (Fin n) (Fin r) ℝ) : (C * Cᵀ)ᵀ = C * Cᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

end Projector

/-! ### The noisy mapping (section 4, equations 4.5-4.7 and appendix C) -/

section Noisy

variable {M N : Matrix (Fin n) (Fin r) ℝ} {C : Matrix (Fin n) (Fin r) ℝ}
  {J : Matrix (Fin n) (Fin n) ℝ} {y ε : ℕ → Fin n → ℝ}

/-- The projector annihilates matrices with columns in `F` from the left:
`(I - CCᵀ) (C B) = 0`. -/
theorem one_sub_proj_mul (hC : Cᵀ * C = 1) (B : Matrix (Fin r) (Fin r) ℝ) :
    (1 - C * Cᵀ) * (C * B) = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc (C * Cᵀ) C B,
    projC_mul hC, sub_self]

/-- Appendix C: `(I - CCᵀ) M = 0` when the columns of `M` lie in `F`. -/
theorem one_sub_proj_mul_M (hC : Cᵀ * C = 1) (hM : ∃ B : Matrix (Fin r) (Fin r) ℝ, M = C * B) :
    (1 - C * Cᵀ) * M = 0 := by
  obtain ⟨B, rfl⟩ := hM
  exact one_sub_proj_mul hC B

/-- Appendix C: `Nᵀ (I - CCᵀ) = 0` when the columns of `N` lie in `F`. -/
theorem Nt_mul_one_sub_proj (hC : Cᵀ * C = 1) (hN : ∃ B : Matrix (Fin r) (Fin r) ℝ, N = C * B) :
    Nᵀ * (1 - C * Cᵀ) = 0 := by
  obtain ⟨BN, rfl⟩ := hN
  rw [← Matrix.transpose_eq_zero]
  rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
    proj_transpose, Matrix.transpose_transpose]
  rw [one_sub_proj_mul hC BN]

/-- Appendix C: the recurrence matrix `J = MNᵀ` annihilates the orthogonal
complement of `F` from the right. -/
theorem J_mul_one_sub_proj (hC : Cᵀ * C = 1) (hJ : J = M * Nᵀ)
    (hM : ∃ B : Matrix (Fin r) (Fin r) ℝ, M = C * B)
    (hN : ∃ B : Matrix (Fin r) (Fin r) ℝ, N = C * B) : J * (1 - C * Cᵀ) = 0 := by
  rw [hJ, Matrix.mul_assoc M Nᵀ (1 - C * Cᵀ), Nt_mul_one_sub_proj hC hN,
    Matrix.mul_zero]

/-- Identity (C.1) of appendix C: `CCᵀ J CCᵀ = J` for `J = MNᵀ` whenever the
columns of `M` and `N` all lie in the subspace `F` spanned by the columns of
the orthonormal matrix `C`. -/
theorem proj_recurrence (hC : Cᵀ * C = 1) (hJ : J = M * Nᵀ)
    (hM : ∃ B : Matrix (Fin r) (Fin r) ℝ, M = C * B)
    (hN : ∃ B : Matrix (Fin r) (Fin r) ℝ, N = C * B) :
    C * Cᵀ * J * (C * Cᵀ) = J := by
  have hI : C * Cᵀ + (1 - C * Cᵀ) = 1 := by
    rw [add_comm, sub_add_cancel]
  have hjl : (1 - C * Cᵀ) * J = 0 := by
    rw [hJ, ← Matrix.mul_assoc (1 - C * Cᵀ) M Nᵀ, one_sub_proj_mul_M hC hM,
      Matrix.zero_mul]
  have hjcr : C * Cᵀ * J * (1 - C * Cᵀ) = 0 := by
    rw [Matrix.mul_assoc (C * Cᵀ) J (1 - C * Cᵀ), J_mul_one_sub_proj hC hJ hM hN,
      Matrix.mul_zero]
  have hjlc : (1 - C * Cᵀ) * J * (C * Cᵀ) = 0 := by
    rw [hjl, Matrix.zero_mul]
  have hjl2 : (1 - C * Cᵀ) * J * (1 - C * Cᵀ) = 0 := by
    rw [hjl, Matrix.zero_mul]
  have hexpand : (C * Cᵀ + (1 - C * Cᵀ)) * J * (C * Cᵀ + (1 - C * Cᵀ))
      = C * Cᵀ * J * (C * Cᵀ) + (1 - C * Cᵀ) * J * (C * Cᵀ)
        + C * Cᵀ * J * (1 - C * Cᵀ) + (1 - C * Cᵀ) * J * (1 - C * Cᵀ) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    abel
  have hJ' : (C * Cᵀ + (1 - C * Cᵀ)) * J * (C * Cᵀ + (1 - C * Cᵀ)) = J := by
    rw [hI, Matrix.one_mul, Matrix.mul_one]
  calc C * Cᵀ * J * (C * Cᵀ)
      = C * Cᵀ * J * (C * Cᵀ) + (1 - C * Cᵀ) * J * (C * Cᵀ)
          + C * Cᵀ * J * (1 - C * Cᵀ) + (1 - C * Cᵀ) * J * (1 - C * Cᵀ) := by
        rw [hjlc, hjcr, hjl2]
        simp
    _ = (C * Cᵀ + (1 - C * Cᵀ)) * J * (C * Cᵀ + (1 - C * Cᵀ)) := hexpand.symm
    _ = J := hJ'

variable (hC : Cᵀ * C = 1) (hJ : J = M * Nᵀ) (hM : ∃ B : Matrix (Fin r) (Fin r) ℝ, M = C * B)
    (hN : ∃ B : Matrix (Fin r) (Fin r) ℝ, N = C * B)
  (hy : ∀ t, y (t+1) = J *ᵥ y t + ε t)

/-- The latent state of the noisy mapping, equation 4.5: `x_t = Cᵀ y_t`. -/
def noisyLatent (C : Matrix (Fin n) (Fin r) ℝ) (y : ℕ → Fin n → ℝ) (t : ℕ) :
    Fin r → ℝ := Cᵀ *ᵥ y t

/-- The latent dynamics noise, equation 4.6: `w_t = Cᵀ ε_t`. -/
def noisyLatentNoise (C : Matrix (Fin n) (Fin r) ℝ) (ε : ℕ → Fin n → ℝ) (t : ℕ) :
    Fin r → ℝ := Cᵀ *ᵥ ε t

/-- The observation noise, equation 4.7: `v_t = (I - CCᵀ) y_t`. -/
def noisyObsNoise (C : Matrix (Fin n) (Fin r) ℝ) (y : ℕ → Fin n → ℝ) (t : ℕ) :
    Fin n → ℝ := (1 - C * Cᵀ) *ᵥ y t

/-- The recurrence matrix of the equivalent LDS, equation 4.6: `A = Cᵀ J C`. -/
def noisyLatentDynamics (C : Matrix (Fin n) (Fin r) ℝ) (J : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin r) (Fin r) ℝ := Cᵀ * J * C

/-- The latent dynamics noise covariance, equation 4.6: `Q = Cᵀ P C`. -/
def noisyLatentNoiseCov (C : Matrix (Fin n) (Fin r) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin r) (Fin r) ℝ := Cᵀ * P * C

/-- The observation noise covariance (appendix C): `R = (I - CCᵀ) P (I - CCᵀ)`. -/
def noisyObsNoiseCov (C : Matrix (Fin n) (Fin r) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (1 - C * Cᵀ) * P * (1 - C * Cᵀ)

/-- Bridging lemma: applying the LDS recurrence matrix to the latent state is
the same as composing the projections. -/
theorem noisyLatentDynamics_apply (t : ℕ) :
    noisyLatentDynamics C J *ᵥ noisyLatent C y t = Cᵀ *ᵥ (J *ᵥ (C *ᵥ (Cᵀ *ᵥ y t))) := by
  simp only [noisyLatentDynamics, noisyLatent]
  rw [← mulVec_mulVec, ← mulVec_mulVec]

include hC hJ hM hN hy

/-- The activity splits into its component in `F` and its orthogonal
complement. -/
theorem split_mulVec (t : ℕ) :
    y t = (C * Cᵀ) *ᵥ y t + (1 - C * Cᵀ) *ᵥ y t := by
  rw [← Matrix.add_mulVec, add_comm (C * Cᵀ) (1 - C * Cᵀ),
    sub_add_cancel, Matrix.one_mulVec]

theorem J_mul_one_sub_proj_mulVec (t : ℕ) :
    J *ᵥ ((1 - C * Cᵀ) *ᵥ y t) = 0 := by
  rw [mulVec_mulVec, J_mul_one_sub_proj hC hJ hM hN, Matrix.zero_mulVec]

/-- Equation 4.6: the latent state follows linear dynamics driven by the
projected recurrence noise `w_t = Cᵀ ε_t`, with recurrence matrix
`A = Cᵀ J C`. -/
theorem noisy_latent_recursion (t : ℕ) :
    Cᵀ *ᵥ y (t+1) = Cᵀ *ᵥ (J *ᵥ (C *ᵥ (Cᵀ *ᵥ y t))) + Cᵀ *ᵥ ε t := by
  have key : J *ᵥ y t = J *ᵥ (C *ᵥ (Cᵀ *ᵥ y t)) := by
    have e1 : C *ᵥ (Cᵀ *ᵥ y t) = (C * Cᵀ) *ᵥ y t :=
      mulVec_mulVec (y t) C Cᵀ
    have e2 : (1 - C * Cᵀ) *ᵥ y t + (C * Cᵀ) *ᵥ y t = y t := by
      rw [← Matrix.add_mulVec, sub_add_cancel, Matrix.one_mulVec]
    conv_lhs => rw [← e2]
    rw [Matrix.mulVec_add, J_mul_one_sub_proj_mulVec hC hJ hM hN hy t, zero_add, e1]
  rw [hy t, mulVec_add, key]

/-- Equation 4.6 in terms of the recurrence matrix `A = CᵀJC` of the equivalent
LDS. -/
theorem noisy_latent_recursion' (t : ℕ) :
    noisyLatent C y (t+1) =
      noisyLatentDynamics C J *ᵥ noisyLatent C y t + noisyLatentNoise C ε t := by
  rw [noisyLatentDynamics_apply]
  exact noisy_latent_recursion hC hJ hM hN hy t

/-- The observation noise at time `t+1` is the freshly injected noise
`ε_t` projected orthogonally to `F` (appendix C): `v_{t+1} = (I - CCᵀ) ε_t`. -/
theorem noisy_obs_noise_eq (t : ℕ) :
    noisyObsNoise C y (t+1) = (1 - C * Cᵀ) *ᵥ ε t := by
  have hjl : (1 - C * Cᵀ) * J = 0 := by
    rw [hJ, ← Matrix.mul_assoc (1 - C * Cᵀ) M Nᵀ, one_sub_proj_mul_M hC hM,
      Matrix.zero_mul]
  show (1 - C * Cᵀ) *ᵥ y (t+1) = (1 - C * Cᵀ) *ᵥ ε t
  rw [hy t, Matrix.mulVec_add,
    mulVec_mulVec (v := y t) (M := 1 - C * Cᵀ) (N := J),
    hjl, Matrix.zero_mulVec, zero_add]

/-- Equation 4.7: the activity is a noisy observation of the latent state. -/
theorem noisy_observation (t : ℕ) :
    y (t+1) = C *ᵥ noisyLatent C y (t+1) + noisyObsNoise C y (t+1) := by
  show y (t+1) = C *ᵥ (Cᵀ *ᵥ y (t+1)) + (1 - C * Cᵀ) *ᵥ y (t+1)
  rw [mulVec_mulVec (M := C) (N := Cᵀ) (v := y (t+1)), ← Matrix.add_mulVec,
    add_comm (C * Cᵀ) (1 - C * Cᵀ), sub_add_cancel, Matrix.one_mulVec]

/-! ### Subsampled RNNs (section 4.1, equations 4.8-4.9) -/

/-- Section 4.1: subsampling the activity of a low-rank RNN with the
projection `D` (selecting `k` of the `n` neurons, equation 4.8) preserves the
LDS form of appendix C: the subsampled activity is a noisy observation of the
same latent state, with observation matrix `D C` and observation noise
`D v_t` (equation 4.9).  In particular the statistics of the subsampled
activity are those of a latent LDS model — in general non-Markovian — rather
than those of an RNN with `k` units. -/
theorem noisy_subsampled_observation {k : ℕ} {D : Matrix (Fin k) (Fin n) ℝ}
    (o : ℕ → Fin k → ℝ) (ho : ∀ t, o t = D *ᵥ y t) (t : ℕ) :
    o t = (D * C) *ᵥ noisyLatent C y t + D *ᵥ noisyObsNoise C y t := by
  rw [ho]
  simp only [noisyLatent, noisyObsNoise]
  rw [mulVec_mulVec (v := y t) (M := D * C) (N := Cᵀ),
    Matrix.mul_assoc D C Cᵀ,
    ← mulVec_mulVec (v := y t) (M := D) (N := C * Cᵀ), ← Matrix.mulVec_add,
    ← split_mulVec hC hJ hM hN hy t]

end Noisy

/-! ### Covariance decomposition of the noise (appendix C) -/

section NoiseCov

variable {C : Matrix (Fin n) (Fin r) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}

/-- Appendix C: under the hypothesis that `P` is symmetric and maps the
subspace `F` into itself (`(I - CCᵀ) P C = 0`, i.e. all eigenvectors of `P` are
aligned with or orthogonal to `F`), the projected observation noise is
uncorrelated with the latent noise: `Cᵀ P (I - CCᵀ) = 0`. -/
theorem obs_latent_noise_uncorrelated (hP : Pᵀ = P)
    (hPC : (1 - C * Cᵀ) * P * C = 0) : Cᵀ * P * (1 - C * Cᵀ) = 0 := by
  rw [← Matrix.transpose_eq_zero]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_one, proj_transpose, Matrix.transpose_transpose, hP,
    ← Matrix.mul_assoc (1 - C * Cᵀ) P C, hPC]

/-- Appendix C: `(1 - CCᵀ) P (CCᵀ) = 0`. -/
theorem obs_noise_mul_proj (hPC : (1 - C * Cᵀ) * P * C = 0) :
    (1 - C * Cᵀ) * P * (C * Cᵀ) = 0 := by
  rw [Matrix.mul_assoc (1 - C * Cᵀ) P (C * Cᵀ), ← Matrix.mul_assoc P C Cᵀ,
    ← Matrix.mul_assoc (1 - C * Cᵀ) (P * C) Cᵀ,
    ← Matrix.mul_assoc (1 - C * Cᵀ) P C, hPC, Matrix.zero_mul]

/-- Appendix C, main covariance decomposition: if `P` is symmetric and maps `F`
into itself, then `P = (CCᵀ) P (CCᵀ) + (I - CCᵀ) P (I - CCᵀ)`, i.e. the RNN
noise covariance splits into the latent noise covariance fed back through the
observation matrix and a degenerate observation noise covariance with kernel
containing `F`. -/
theorem noise_cov_decomposition (hP : Pᵀ = P) (hPC : (1 - C * Cᵀ) * P * C = 0) :
    P = (C * Cᵀ) * P * (C * Cᵀ) + (1 - C * Cᵀ) * P * (1 - C * Cᵀ) := by
  have h1 : (1 - C * Cᵀ) * (P * C) = 0 := by
    rw [← Matrix.mul_assoc (1 - C * Cᵀ) P C]
    exact hPC
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h1
  have hPC' : P * C = C * Cᵀ * (P * C) := h1
  have factA : P * (C * Cᵀ) = C * Cᵀ * P * (C * Cᵀ) := by
    rw [← Matrix.mul_assoc P C Cᵀ, hPC', Matrix.mul_assoc (C * Cᵀ) (P * C) Cᵀ,
      Matrix.mul_assoc P C Cᵀ, ← Matrix.mul_assoc (C * Cᵀ) P (C * Cᵀ)]
  have factC : C * Cᵀ * P * (1 - C * Cᵀ) = 0 := by
    rw [Matrix.mul_assoc C Cᵀ P, Matrix.mul_assoc C (Cᵀ * P) (1 - C * Cᵀ),
      obs_latent_noise_uncorrelated hP hPC, Matrix.mul_zero]
  rw [← factA, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, factC,
    sub_zero, ← Matrix.mul_add P (C * Cᵀ) (1 - C * Cᵀ),
    add_comm (C * Cᵀ) (1 - C * Cᵀ), sub_add_cancel, Matrix.mul_one]

/-- In terms of the covariance matrices `Q = CᵀPC` and `R = (I - CCᵀ) P (I - CCᵀ)`
of the equivalent LDS: `P = C Q Cᵀ + R` (appendix C). -/
theorem noise_cov_decomposition' (hP : Pᵀ = P) (hPC : (1 - C * Cᵀ) * P * C = 0) :
    P = C * noisyLatentNoiseCov C P * Cᵀ + noisyObsNoiseCov C P := by
  rw [noisyLatentNoiseCov, noisyObsNoiseCov,
    ← Matrix.mul_assoc C (Cᵀ * P) C, ← Matrix.mul_assoc C Cᵀ P,
    Matrix.mul_assoc ((C * Cᵀ) * P) C Cᵀ]
  exact noise_cov_decomposition hP hPC

end NoiseCov

/-! ### Dimension of the extended latent space (section 4) -/

section Dimension

variable {M N : Matrix (Fin n) (Fin r) ℝ}

/-- A full-column-rank matrix defines an injective map on vectors. -/
theorem mulVec_injective (hM : (Mᵀ * M).det ≠ 0) :
    Function.Injective (M *ᵥ ·) := by
  intro v w hvw
  have h := congrArg (fun u : Fin n → ℝ => pinv M *ᵥ u) hvw
  rw [mulVec_mulVec, pinv_mul_eq_one hM, Matrix.one_mulVec, mulVec_mulVec,
    pinv_mul_eq_one hM, Matrix.one_mulVec] at h
  exact h

/-- The column space of a full-column-rank `n × r` matrix has dimension `r`. -/
theorem finrank_range_mulVecLin (hM : (Mᵀ * M).det ≠ 0) :
    Module.finrank ℝ (LinearMap.range M.mulVecLin) = r := by
  have hinj : Function.Injective M.mulVecLin := fun v w hvw => mulVec_injective hM hvw
  rw [LinearMap.finrank_range_of_inj hinj]
  simp

/-- Section 4: the subspace `F` spanned by the columns of `M` and `N` has
dimension at most `2r`. -/
theorem finrank_span_le (hM : (Mᵀ * M).det ≠ 0) (hN : (Nᵀ * N).det ≠ 0) :
    Module.finrank ℝ
      ((LinearMap.range M.mulVecLin) ⊔ (LinearMap.range N.mulVecLin) : Submodule ℝ (Fin n → ℝ))
      ≤ 2 * r := by
  have h1 := Submodule.finrank_add_le_finrank_add_finrank
    (K := ℝ) (LinearMap.range M.mulVecLin) (LinearMap.range N.mulVecLin)
  rw [finrank_range_mulVecLin hM, finrank_range_mulVecLin hN] at h1
  omega

/-- Section 4 and appendix C: if `C` is an orthonormal basis of the subspace
`F` spanned by the columns of `M` and `N`, then the dimension `d` of the
extended latent space satisfies `r ≤ d ≤ 2r`: the latent dimensionality of the
equivalent LDS is at most twice the rank of the RNN. -/
theorem dim_le_twice_rank {C : Matrix (Fin n) (Fin d) ℝ}
    (hC : Cᵀ * C = 1) (hM : (Mᵀ * M).det ≠ 0) (hN : (Nᵀ * N).det ≠ 0)
    (hM' : ∃ B : Matrix (Fin d) (Fin r) ℝ, M = C * B)
    (hN' : ∃ B : Matrix (Fin d) (Fin r) ℝ, N = C * B)
    (hspan : LinearMap.range C.mulVecLin ≤
      (LinearMap.range M.mulVecLin) ⊔ (LinearMap.range N.mulVecLin)) :
    r ≤ d ∧ d ≤ 2 * r := by
  have hCd : Module.finrank ℝ (LinearMap.range C.mulVecLin) = d :=
    finrank_range_mulVecLin (by rw [hC, Matrix.det_one]; exact one_ne_zero)
  have hMC : LinearMap.range M.mulVecLin ≤ LinearMap.range C.mulVecLin := by
    obtain ⟨B, rfl⟩ := hM'
    intro w hw
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hw
    refine LinearMap.mem_range.mpr ⟨B *ᵥ v, ?_⟩
    show C *ᵥ (B *ᵥ v) = w
    rw [mulVec_mulVec]
    show (C * B).mulVecLin v = w
    exact hv
  have hr : r ≤ d := by
    have h := Submodule.finrank_mono (R := ℝ) hMC
    rw [hCd, finrank_range_mulVecLin hM] at h
    omega
  have hd : d ≤ 2 * r := by
    have h := Submodule.finrank_mono (R := ℝ) hspan
    rw [hCd] at h
    have h2 := finrank_span_le hM hN
    omega
  exact ⟨hr, hd⟩

end Dimension

end LdsRnn
