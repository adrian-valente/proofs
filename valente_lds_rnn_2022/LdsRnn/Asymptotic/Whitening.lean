/-
Copyright (c) 2026. All rights reserved.
-/
import LdsRnn.Asymptotic.KalmanGain

/-!
# Change of basis and whitening (Appendix B)

Appendix B of "Probing the Relationship Between Latent Linear Dynamical Systems and
Low-Rank RNN Models" (Valente, Ostojic & Pillow, 2022) reduces, "without loss of
generality", to whitened coordinates. This file justifies that reduction: the
steady-state Kalman gain of eq. (A.9) (`LdsRnn.Asymptotic.kalmanGain`) transforms
covariantly under an invertible change of latent basis (`x ↦ L x`) and of observation
basis (`y ↦ B y`), where the transformed system is

`V' = L * V * Lᵀ`,   `C' = B * C * L⁻¹`,   `R' = B * R * Bᵀ`:

* `kalmanGain_basisChange_mulB`: `K' * B = L * K`, i.e. `K' = L * K * Bᵀ⁻¹`;
* `kalmanGain_mulC_basisChange`: `K' * C' = L * (K * C) * L⁻¹`;
* `kalmanGain_mulC_basisChange_eq_one`: the Markovianity criterion `K * C = 1`
  (cf. `LdsRnn.kalman_markov_step`) is invariant under such a change of bases.

Note: the *existence* of whitening bases, i.e. that for positive definite `V` and `R`
one can choose `L`, `B` with `L * V * Lᵀ = 1` and `B * R * Bᵀ = 1`, follows from the
spectral theorem for real symmetric matrices and is not formalized here; the
covariance laws above are what the whitening argument actually needs.
-/

open Matrix

namespace LdsRnn.Asymptotic

section Aux

variable {m k : ℕ}

/-- If `x * a = 1` and `a` is nonsingular, then `x = a⁻¹`. -/
theorem leftInv_eq_nonsingInv {A : Matrix (Fin m) (Fin m) ℝ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A.det) (h : X * A = 1) : X = A⁻¹ := by
  calc X = X * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
    _ = (X * A) * A⁻¹ := (Matrix.mul_assoc X A (A⁻¹ : Matrix (Fin m) (Fin m) ℝ)).symm
    _ = A⁻¹ := by rw [h, one_mul]

/-- `a⁻¹ * (a * b) = b` for nonsingular `a`. -/
theorem invMul_mul_cancel {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det)
    {B : Matrix (Fin m) (Fin k) ℝ} : A⁻¹ * (A * B) = B := by
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

/-- `a * (a⁻¹ * b) = b` for nonsingular `a`. -/
theorem mulInv_mul_cancel {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det) {B : Matrix (Fin m) (Fin k) ℝ} :
    A * (A⁻¹ * B) = B := by
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.one_mul]

/-- `(y * a) * a⁻¹ = y` for nonsingular `a`. -/
theorem mul_mulInv_cancel {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det)
    {Y : Matrix (Fin m) (Fin m) ℝ} : (Y * A) * A⁻¹ = Y := by
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.mul_one]

/-- The inverse of a product of nonsingular square matrices. -/
theorem inv_mul_eq {A B : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det)
    (hB : IsUnit B.det) : (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  have hdet : IsUnit (A * B).det := by rw [Matrix.det_mul]; exact hA.mul hB
  have hprod : (B⁻¹ * A⁻¹) * (A * B) = 1 := by
    rw [Matrix.mul_assoc B⁻¹ A⁻¹ (A * B), invMul_mul_cancel hA,
      Matrix.nonsing_inv_mul B hB]
  exact (leftInv_eq_nonsingInv hdet hprod).symm

end Aux

section Whitening

variable {n d : ℕ}

/-- Auxiliary computation: the innovation covariance of the transformed system
`(V ↦ L * V * Lᵀ, C ↦ B * C * L⁻¹, R ↦ B * R * Bᵀ)` is `B` times the original
innovation covariance, times `Bᵀ`. -/
theorem transformed_quadratic {L : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnit L.det) (V : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    (B * C * L⁻¹) * (L * V * Lᵀ) * (B * C * L⁻¹)ᵀ + B * R * Bᵀ
      = B * (C * V * Cᵀ + R) * Bᵀ := by
  have hLT : IsUnit Lᵀ.det := by rw [Matrix.det_transpose]; exact hL
  simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, invMul_mul_cancel hL,
    mulInv_mul_cancel hLT]

/-- The inverse of the transformed innovation covariance. -/
theorem transformed_quadratic_inv {M B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) (hM : IsUnit M.det) :
    ((B * M) * Bᵀ)⁻¹ = (Bᵀ)⁻¹ * (M⁻¹ * B⁻¹) := by
  have hBT : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact hB
  have hBM : IsUnit (B * M).det := by rw [Matrix.det_mul]; exact hB.mul hM
  rw [inv_mul_eq hBM hBT, inv_mul_eq hB hM]

/-- **Appendix B: change of basis.** Under an invertible change of latent basis
(`x ↦ L x`) and observation basis (`y ↦ B y`), the steady-state gain of the
transformed system satisfies `K' * B = L * K`, i.e. `K' = L * K * Bᵀ⁻¹`. This
computation is what justifies the "without loss of generality" whitening reduction
in Appendix B. -/
theorem kalmanGain_basisChange_mulB
    {L : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnit L.det) (hB : IsUnit B.det)
    (V : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit (C * V * Cᵀ + R).det) :
    kalmanGain (L * V * Lᵀ) (B * C * L⁻¹) (B * R * Bᵀ) * B
      = L * kalmanGain V C R := by
  have hLT : IsUnit Lᵀ.det := by rw [Matrix.det_transpose]; exact hL
  have hBT : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact hB
  have hquad := transformed_quadratic (B := B) hL V C R
  have hinv : ((B * (C * V * Cᵀ + R)) * Bᵀ)⁻¹
      = (Bᵀ)⁻¹ * ((C * V * Cᵀ + R)⁻¹ * B⁻¹) :=
    transformed_quadratic_inv hB hM
  simp only [kalmanGain]
  rw [hquad, hinv]
  simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul B hB, mulInv_mul_cancel hLT, mulInv_mul_cancel hBT,
    Matrix.mul_one]

/-- Corollary: under a change of bases, `K * C` transforms by similarity,
`K' * C' = L * (K * C) * L⁻¹`. -/
theorem kalmanGain_mulC_basisChange
    {L : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnit L.det) (hB : IsUnit B.det)
    (V : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit (C * V * Cᵀ + R).det) :
    kalmanGain (L * V * Lᵀ) (B * C * L⁻¹) (B * R * Bᵀ) * (B * C * L⁻¹)
      = L * (kalmanGain V C R * C) * L⁻¹ := by
  have h1 := kalmanGain_basisChange_mulB hL hB V C R hM
  rw [← Matrix.mul_assoc (kalmanGain (L * V * Lᵀ) (B * C * L⁻¹) (B * R * Bᵀ))
    (B * C) L⁻¹, ← Matrix.mul_assoc (kalmanGain (L * V * Lᵀ) (B * C * L⁻¹)
    (B * R * Bᵀ)) B C, h1, ← Matrix.mul_assoc L (kalmanGain V C R) C]

/-- The Markovianity criterion `K * C = 1` (cf. `LdsRnn.kalman_markov_step`) is
invariant under a change of bases. -/
theorem kalmanGain_mulC_basisChange_eq_one
    {L : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnit L.det) (hB : IsUnit B.det)
    (V : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit (C * V * Cᵀ + R).det) :
    kalmanGain (L * V * Lᵀ) (B * C * L⁻¹) (B * R * Bᵀ) * (B * C * L⁻¹) = 1 ↔
      kalmanGain V C R * C = 1 := by
  rw [kalmanGain_mulC_basisChange hL hB V C R hM]
  constructor
  · intro h
    have h2 := congrArg (fun X : Matrix (Fin d) (Fin d) ℝ => L⁻¹ * (X * L)) h
    simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul,
      Matrix.nonsing_inv_mul L hL, invMul_mul_cancel hL] at h2
    exact h2
  · intro h
    rw [h, Matrix.mul_one, Matrix.mul_nonsing_inv L hL]

end Whitening

end LdsRnn.Asymptotic
