import Mathlib
import FunahashiNakamuraRnn.Basic
import FunahashiNakamuraRnn.Approximation
import FunahashiNakamuraRnn.ODE

/-!
# Funahashi & Nakamura (1993): embedding the leaky integrator into a pure RNN (Step D2)

This file formalizes Step D2 of the proof of Theorem 3':

The leaky integrator `x̄' = -(1/τ)x̄ + A·σ(B·x̄ + θ)` is embedded into a pure RNN
`u' = -(1/τ)u + W·σ(u)` on an augmented state space `ℝⁿ⁺ᴺ` via the block weight matrix
`W = [[0, A], [0, B·A]]`.

The key mathematical insight:
- Augmented state: `z = (x, y)` where `y = B·x + θ`
- Leaky trajectory gives: `x' = -(1/τ)x + A·σ(y)`, `y' = -(1/τ)y + (1/τ)θ + (B·A)·σ(y)`
- Pure RNN with block matrix gives: `z' = (-(1/τ)x + A·σ(y), -(1/τ)y + (B·A)·σ(y))`
- Difference: only in the y component, bounded by `‖θ‖/τ`

The main definitions are:

* `blockWeightMatrix` — the block matrix `[[0, A], [0, BA]]` on `Fin (n+N)`;
* `embedState` — combines `x` and `y` into an augmented state;
* `embeddedVectorField` — the vector field on the augmented space;
* `pureRnnVectorField` — the pure RNN field (same as `rnnVectorField`);
* `norm_embeddedVectorField_sub_pureRnn_le` — the key norm bound `≤ ‖θ‖/τ`.
-/

open Set Filter Metric
open scoped Topology NNReal

namespace FunahashiNakamuraRnn

variable {n N : ℕ}

/-! ## Auxiliary projections -/

/-- Extract the last `N` components (the "hidden" part) from an augmented state
`Fin (n + N) → ℝ`. -/
def rnnHidden (z : Fin (n + N) → ℝ) : Fin N → ℝ :=
  fun j => z (Fin.natAdd n j)

@[simp]
theorem rnnHidden_append (x : Fin n → ℝ) (y : Fin N → ℝ) :
    rnnHidden (Fin.append x y) = y := by
  ext j
  simp [rnnHidden, Fin.append_right]

@[simp]
theorem rnnOutput_append (x : Fin n → ℝ) (y : Fin N → ℝ) :
    rnnOutput (Fin.append x y) = x := by
  ext i
  simp [rnnOutput, Fin.append_left]

/-- Reconstruct `z` from its output and hidden parts: `Fin.append (rnnOutput z) (rnnHidden z) = z`. -/
theorem append_rnnOutput_rnnHidden (z : Fin (n + N) → ℝ) :
    Fin.append (rnnOutput z) (rnnHidden z) = z := by
  ext i
  refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i
  · simp [rnnOutput, Fin.append_left]
  · simp [rnnHidden, Fin.append_right]

/-! ## Block weight matrix -/

/-- The block weight matrix `[[0, A], [0, BA]]` on `Fin (n+N) × Fin (n+N)`.

* Top-left (n×n): zero
* Top-right (n×N): `A`
* Bottom-left (N×n): zero
* Bottom-right (N×N): `BA` -/
def blockWeightMatrix (A : Matrix (Fin n) (Fin N) ℝ) (BA : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (n + N)) (Fin (n + N)) ℝ :=
  fun i j =>
    Fin.addCases
      (fun (i' : Fin n) =>
        Fin.addCases
          (fun (_j' : Fin n) => (0 : ℝ))
          (fun (j' : Fin N) => A i' j')
          j)
      (fun (i' : Fin N) =>
        Fin.addCases
          (fun (_j' : Fin n) => (0 : ℝ))
          (fun (j' : Fin N) => BA i' j')
          j)
      i

@[simp]
theorem blockWeightMatrix_apply_left_left (A : Matrix (Fin n) (Fin N) ℝ)
    (BA : Matrix (Fin N) (Fin N) ℝ) (i : Fin n) (j : Fin n) :
    blockWeightMatrix A BA (Fin.castAdd N i) (Fin.castAdd N j) = 0 := by
  simp [blockWeightMatrix]

@[simp]
theorem blockWeightMatrix_apply_left_right (A : Matrix (Fin n) (Fin N) ℝ)
    (BA : Matrix (Fin N) (Fin N) ℝ) (i : Fin n) (j : Fin N) :
    blockWeightMatrix A BA (Fin.castAdd N i) (Fin.natAdd n j) = A i j := by
  simp [blockWeightMatrix]

@[simp]
theorem blockWeightMatrix_apply_right_left (A : Matrix (Fin n) (Fin N) ℝ)
    (BA : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (j : Fin n) :
    blockWeightMatrix A BA (Fin.natAdd n i) (Fin.castAdd N j) = 0 := by
  simp [blockWeightMatrix]

@[simp]
theorem blockWeightMatrix_apply_right_right (A : Matrix (Fin n) (Fin N) ℝ)
    (BA : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) (j : Fin N) :
    blockWeightMatrix A BA (Fin.natAdd n i) (Fin.natAdd n j) = BA i j := by
  simp [blockWeightMatrix]

/-! ## Sum splitting lemma -/

/-- Split a sum over `Fin (n+N)` into sums over `Fin n` and `Fin N`. -/
theorem sum_fin_add (f : Fin (n + N) → ℝ) :
    (∑ j : Fin (n + N), f j) =
    (∑ j : Fin n, f (Fin.castAdd N j)) + (∑ j : Fin N, f (Fin.natAdd n j)) := by
  let e := finSumFinEquiv (m := n) (n := N)
  calc
    (∑ j : Fin (n + N), f j) = (∑ x : Fin n ⊕ Fin N, f (e x)) := by
      rw [Equiv.sum_comp e f]
    _ = (∑ x : Fin n ⊕ Fin N, Sum.elim (fun i => f (Fin.castAdd N i)) (fun j => f (Fin.natAdd n j)) x) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      cases x with
      | inl i => simp [e, finSumFinEquiv_apply_left]
      | inr j => simp [e, finSumFinEquiv_apply_right]
    _ = (∑ j : Fin n, f (Fin.castAdd N j)) + (∑ j : Fin N, f (Fin.natAdd n j)) := by
      simp [Finset.sum_add_distrib]

/-! ## Augmented bias -/

/-- Augment a bias `θ : Fin N → ℝ` to `Fin (n+N) → ℝ` by padding with zeros
in the first `n` components. -/
def augmentedBias (θ : Fin N → ℝ) : Fin (n + N) → ℝ :=
  Fin.append 0 θ

@[simp]
theorem augmentedBias_left (θ : Fin N → ℝ) (i : Fin n) :
    augmentedBias (n := n) θ (Fin.castAdd N i) = 0 := by
  simp [augmentedBias, Fin.append_left]

@[simp]
theorem augmentedBias_right (θ : Fin N → ℝ) (j : Fin N) :
    augmentedBias (n := n) θ (Fin.natAdd n j) = θ j := by
  simp [augmentedBias, Fin.append_right]

/-! ## State embedding -/

/-- Embed a pair `(x, y)` into the augmented state space `Fin (n+N) → ℝ`. -/
def embedState (x : Fin n → ℝ) (y : Fin N → ℝ) : Fin (n + N) → ℝ :=
  Fin.append x y

@[simp]
theorem embedState_left (x : Fin n → ℝ) (y : Fin N → ℝ) (i : Fin n) :
    embedState x y (Fin.castAdd N i) = x i := by
  simp [embedState, Fin.append_left]

@[simp]
theorem embedState_right (x : Fin n → ℝ) (y : Fin N → ℝ) (j : Fin N) :
    embedState x y (Fin.natAdd n j) = y j := by
  simp [embedState, Fin.append_right]

/-! ## Embedded vector field -/

/-- The vector field on the augmented space `Fin (n+N) → ℝ` that makes the
embedding work.

For `z = (x, y)`, this gives:
* First `n` components: `-(1/τ)x + A·σ(y)`
* Last `N` components: `-(1/τ)y + (1/τ)θ + (B·A)·σ(y)`

When `y = B·x + θ`, this matches the derivative of the embedded leaky trajectory. -/
noncomputable def embeddedVectorField (τ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) (θ : Fin N → ℝ) (σ : ℝ → ℝ)
    (z : Fin (n + N) → ℝ) : Fin (n + N) → ℝ :=
  let x := rnnOutput z
  let y := rnnHidden z
  Fin.append
    (-(τ⁻¹) • x + A.mulVec (σ ∘ y))
    (-(τ⁻¹) • y + (τ⁻¹) • θ + (B * A).mulVec (σ ∘ y))

/-- The pure RNN vector field on the augmented space (same as `rnnVectorField`). -/
noncomputable def pureRnnVectorField (τ : ℝ) (W : Matrix (Fin (n + N)) (Fin (n + N)) ℝ)
    (σ : ℝ → ℝ) (z : Fin (n + N) → ℝ) : Fin (n + N) → ℝ :=
  rnnVectorField τ W σ z

/-! ## Difference between embedded and pure RNN fields -/

/-- Expand `pureRnnVectorField` with the block weight matrix on the left part
(first `n` components). -/
theorem pureRnnVectorField_block_left (τ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) (σ : ℝ → ℝ) (z : Fin (n + N) → ℝ) (i : Fin n) :
    pureRnnVectorField τ (blockWeightMatrix A (B * A)) σ z (Fin.castAdd N i) =
    -(τ⁻¹) * z (Fin.castAdd N i) + (A.mulVec (σ ∘ rnnHidden z)) i := by
  simp only [pureRnnVectorField, rnnVectorField, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_apply, rnnHidden, Function.comp_apply]
  congr 1
  -- Goal: ∑ j : Fin (n+N), (blockWeightMatrix A (B*A)) (Fin.castAdd N i) j * σ (z j)
  --       = ∑ j : Fin N, A i j * σ (z (Fin.natAdd n j))
  calc
    (∑ j : Fin (n + N), (blockWeightMatrix A (B * A)) (Fin.castAdd N i) j * σ (z j))
        = (∑ j : Fin n, (blockWeightMatrix A (B * A)) (Fin.castAdd N i) (Fin.castAdd N j) * σ (z (Fin.castAdd N j))) +
          (∑ j : Fin N, (blockWeightMatrix A (B * A)) (Fin.castAdd N i) (Fin.natAdd n j) * σ (z (Fin.natAdd n j))) :=
      sum_fin_add _
    _ = (∑ _j : Fin n, (0 : ℝ)) + (∑ j : Fin N, A i j * σ (z (Fin.natAdd n j))) := by
      simp [blockWeightMatrix_apply_left_left, blockWeightMatrix_apply_left_right]
    _ = ∑ j : Fin N, A i j * σ (z (Fin.natAdd n j)) := by simp

/-- Expand `pureRnnVectorField` with the block weight matrix on the right part
(last `N` components). -/
theorem pureRnnVectorField_block_right (τ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) (σ : ℝ → ℝ) (z : Fin (n + N) → ℝ) (j : Fin N) :
    pureRnnVectorField τ (blockWeightMatrix A (B * A)) σ z (Fin.natAdd n j) =
    -(τ⁻¹) * z (Fin.natAdd n j) + ((B * A).mulVec (σ ∘ rnnHidden z)) j := by
  simp only [pureRnnVectorField, rnnVectorField, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_apply, rnnHidden, Function.comp_apply]
  congr 1
  calc
    (∑ k : Fin (n + N), (blockWeightMatrix A (B * A)) (Fin.natAdd n j) k * σ (z k))
        = (∑ k : Fin n, (blockWeightMatrix A (B * A)) (Fin.natAdd n j) (Fin.castAdd N k) * σ (z (Fin.castAdd N k))) +
          (∑ k : Fin N, (blockWeightMatrix A (B * A)) (Fin.natAdd n j) (Fin.natAdd n k) * σ (z (Fin.natAdd n k))) :=
      sum_fin_add _
    _ = (∑ _k : Fin n, (0 : ℝ)) + (∑ k : Fin N, (B * A) j k * σ (z (Fin.natAdd n k))) := by
      simp [blockWeightMatrix_apply_right_left, blockWeightMatrix_apply_right_right]
    _ = ∑ k : Fin N, (B * A) j k * σ (z (Fin.natAdd n k)) := by simp
    _ = ((B * A).mulVec (σ ∘ rnnHidden z)) j := by
      rw [Matrix.mulVec_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [rnnHidden, Function.comp_apply]

/-- The difference between the embedded field and the pure RNN field with the
block weight matrix is exactly `(0, (1/τ)θ)` — zero in the first `n` components
and `(1/τ)θ` in the last `N` components. -/
theorem embeddedVectorField_sub_pureRnn (τ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) (θ : Fin N → ℝ) (σ : ℝ → ℝ)
    (z : Fin (n + N) → ℝ) :
    embeddedVectorField τ A B θ σ z -
    pureRnnVectorField τ (blockWeightMatrix A (B * A)) σ z =
    Fin.append 0 ((τ⁻¹) • θ) := by
  ext i
  refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i
  · -- Left part (first n components)
    simp only [embeddedVectorField, pureRnnVectorField_block_left τ A B σ z i',
      rnnOutput, Fin.append_left, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      Pi.zero_apply]
    ring
  · -- Right part (last N components)
    simp only [embeddedVectorField, pureRnnVectorField_block_right τ A B σ z j',
      rnnHidden, Fin.append_right, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring

/-- The norm bound: `‖embeddedVectorField - pureRnnVectorField‖ ≤ ‖θ‖ / τ`
for `τ > 0`. This is the key estimate for the Gronwall argument in Step D2. -/
theorem norm_embeddedVectorField_sub_pureRnn_le (τ : ℝ) (hτ_pos : 0 < τ)
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin N) (Fin n) ℝ) (θ : Fin N → ℝ)
    (σ : ℝ → ℝ) (z : Fin (n + N) → ℝ) :
    ‖embeddedVectorField τ A B θ σ z -
     pureRnnVectorField τ (blockWeightMatrix A (B * A)) σ z‖ ≤ ‖θ‖ / τ := by
  rw [embeddedVectorField_sub_pureRnn τ A B θ σ z]
  -- Now we need: ‖Fin.append 0 ((τ⁻¹) • θ)‖ ≤ ‖θ‖ / τ
  set v := (τ⁻¹) • θ with hv_def
  have h_norm_append : ‖Fin.append (0 : Fin n → ℝ) v‖ = ‖v‖ := by
    apply le_antisymm
    · -- ‖Fin.append 0 v‖ ≤ ‖v‖
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
      intro i
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i
      · simp [Fin.append_left, norm_nonneg]
      · simp [Fin.append_right]
        exact norm_le_pi_norm v j'
    · -- ‖v‖ ≤ ‖Fin.append 0 v‖
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
      intro j
      have h := norm_le_pi_norm (Fin.append (0 : Fin n → ℝ) v) (Fin.natAdd n j)
      simp [Fin.append_right] at h
      exact h
  rw [h_norm_append, hv_def]
  -- ‖(τ⁻¹) • θ‖ = ‖τ⁻¹‖ * ‖θ‖
  rw [norm_smul]
  -- For ℝ, ‖τ⁻¹‖ = |τ⁻¹|
  have h_norm_real : ‖(τ⁻¹ : ℝ)‖ = |τ⁻¹| := by simp
  rw [h_norm_real]
  -- |τ⁻¹| = τ⁻¹ for τ > 0 (since τ⁻¹ > 0)
  have h_abs_inv : |τ⁻¹| = τ⁻¹ := abs_of_pos (inv_pos.mpr hτ_pos)
  rw [h_abs_inv]
  -- τ⁻¹ * ‖θ‖ = ‖θ‖ / τ, so the inequality holds
  apply le_of_eq
  field_simp [hτ_pos.ne.symm]

/-! ## Consistency: embedded leaky trajectory follows the embedded field -/

/-- If `x` follows the leaky integrator field, then the embedded state
`embedState x (B·x + θ)` follows the embedded vector field. -/
theorem hasDerivAt_embedState_of_leaky (τ : ℝ) (A : Matrix (Fin n) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin n) ℝ) (θ : Fin N → ℝ) (σ : ℝ → ℝ)
    (x : ℝ → Fin n → ℝ) (t : ℝ)
    (hx : HasDerivAt x (leakyIntegratorField τ A B θ σ (x t)) t) :
    HasDerivAt (fun s => embedState (x s) (B.mulVec (x s) + θ))
      (embeddedVectorField τ A B θ σ (embedState (x t) (B.mulVec (x t) + θ))) t := by
  let v : Fin n → ℝ := leakyIntegratorField τ A B θ σ (x t)
  have hx' : HasDerivAt x v t := hx
  have hx_pi (i : Fin n) : HasDerivAt (fun s => x s i) (v i) t :=
    hasDerivAt_pi.mp hx' i
  have hBx : HasDerivAt (fun s => B.mulVec (x s)) (B.mulVec v) t := by
    rw [hasDerivAt_pi]
    intro j
    simp only [Matrix.mulVec_apply]
    exact HasDerivAt.fun_sum fun k _ => (hx_pi k).const_mul (B j k)
  have hy : HasDerivAt (fun s => B.mulVec (x s) + θ) (B.mulVec v) t := by
    simpa using hBx.add_const θ
  have hy_pi (j : Fin N) :
      HasDerivAt (fun s => (B.mulVec (x s) + θ) j) ((B.mulVec v) j) t :=
    hasDerivAt_pi.mp hy j
  rw [hasDerivAt_pi]
  intro i
  refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i
  · simpa [embedState, embeddedVectorField, rnnOutput, rnnHidden, v,
      leakyIntegratorField, feedforwardVectorField] using hx_pi i'
  · have h_eq : (B.mulVec v) j' =
        embeddedVectorField τ A B θ σ (embedState (x t) (B.mulVec (x t) + θ))
          (Fin.natAdd n j') := by
      simp only [embeddedVectorField, embedState, rnnOutput_append, rnnHidden_append, Fin.append_right,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul,
        Function.comp_apply]
      simp only [v, leakyIntegratorField, feedforwardVectorField, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply]
      ring
    simpa only [embedState_right, Pi.add_apply, h_eq] using hy_pi j'

/-! ## Global Lipschitz bound for the embedded field -/

/-- The embedded vector field is globally Lipschitz with constant
`L_max = 1/τ + S_W * L_σ` where `S_W` is a matrix absolute sum bound and
`L_σ` is the Lipschitz constant of `σ`.

For `τ ≥ 1`, this gives the `τ`-independent bound `L_max ≤ 1 + S_W * L_σ`. -/
theorem lipschitzWith_embeddedVectorField (τ : ℝ) (hτ_pos : 0 < τ)
    (A : Matrix (Fin n) (Fin N) ℝ) (B : Matrix (Fin N) (Fin n) ℝ) (θ : Fin N → ℝ)
    (σ : ℝ → ℝ) (hσ : IsRnnSigmoid σ) :
    ∃ L : NNReal, LipschitzWith L (embeddedVectorField τ A B θ σ) := by
  rcases IsRnnSigmoid.lipschitz hσ with ⟨Lσ, hLσ⟩
  have h_sub (z w : Fin (n + N) → ℝ) :
      embeddedVectorField τ A B θ σ z - embeddedVectorField τ A B θ σ w =
        Fin.append
          (-(τ⁻¹) • (rnnOutput z - rnnOutput w) +
            A.mulVec ((σ ∘ rnnHidden z) - (σ ∘ rnnHidden w)))
          (-(τ⁻¹) • (rnnHidden z - rnnHidden w) +
            (B * A).mulVec ((σ ∘ rnnHidden z) - (σ ∘ rnnHidden w))) := by
    ext i
    refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i
    · simp only [embeddedVectorField, Fin.append_left, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, rnnOutput, rnnHidden, Matrix.mulVec_sub,
        Function.comp_apply]
      ring
    · simp only [embeddedVectorField, Fin.append_right, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, rnnOutput, rnnHidden, Matrix.mulVec_sub,
        Function.comp_apply]
      ring
  have norm_append_le_max (u : Fin n → ℝ) (v : Fin N → ℝ) :
      ‖Fin.append u v‖ ≤ max ‖u‖ ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg u).trans (le_max_left _ _))).mpr ?_
    intro i
    refine Fin.addCases (fun i' => ?_) (fun j' => ?_) i
    · simp only [Fin.append_left]
      exact (norm_le_pi_norm u i').trans (le_max_left _ _)
    · simp only [Fin.append_right]
      exact (norm_le_pi_norm v j').trans (le_max_right _ _)
  have h_output (z w : Fin (n + N) → ℝ) :
      ‖rnnOutput z - rnnOutput w‖ ≤ ‖z - w‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
    intro i
    simpa only [rnnOutput, Pi.sub_apply] using
      norm_le_pi_norm (z - w) (Fin.castAdd N i)
  have h_hidden (z w : Fin (n + N) → ℝ) :
      ‖rnnHidden z - rnnHidden w‖ ≤ ‖z - w‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
    intro j
    simpa only [rnnHidden, Pi.sub_apply] using
      norm_le_pi_norm (z - w) (Fin.natAdd n j)
  have h_sigma (y z : Fin N → ℝ) :
      ‖(σ ∘ y) - (σ ∘ z)‖ ≤ (Lσ : ℝ) * ‖y - z‖ := by
    refine (pi_norm_le_iff_of_nonneg
      (mul_nonneg Lσ.coe_nonneg (norm_nonneg _))).mpr ?_
    intro j
    calc
      ‖((σ ∘ y) - (σ ∘ z)) j‖ = dist (σ (y j)) (σ (z j)) := by
        simp [Real.dist_eq, Real.norm_eq_abs, Function.comp_apply, Pi.sub_apply]
      _ ≤ (Lσ : ℝ) * dist (y j) (z j) := hLσ.dist_le_mul _ _
      _ = (Lσ : ℝ) * ‖(y - z) j‖ := by
        simp [Real.dist_eq, Real.norm_eq_abs, Pi.sub_apply]
      _ ≤ (Lσ : ℝ) * ‖y - z‖ :=
        mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - z) j) Lσ.coe_nonneg
  have h_sigma' (z w : Fin (n + N) → ℝ) :
      ‖(σ ∘ rnnHidden z) - (σ ∘ rnnHidden w)‖ ≤ (Lσ : ℝ) * ‖z - w‖ :=
    (h_sigma _ _).trans
      (mul_le_mul_of_nonneg_left (h_hidden z w) Lσ.coe_nonneg)
  have h_c_output (z w : Fin (n + N) → ℝ) :
      ‖-(τ⁻¹) • (rnnOutput z - rnnOutput w)‖ ≤ |τ⁻¹| * ‖z - w‖ := by
    calc
      ‖-(τ⁻¹) • (rnnOutput z - rnnOutput w)‖ =
          |τ⁻¹| * ‖rnnOutput z - rnnOutput w‖ := by
        rw [norm_smul]
        simp [Real.norm_eq_abs]
      _ ≤ |τ⁻¹| * ‖z - w‖ :=
        mul_le_mul_of_nonneg_left (h_output z w) (abs_nonneg _)
  have h_c_hidden (z w : Fin (n + N) → ℝ) :
      ‖-(τ⁻¹) • (rnnHidden z - rnnHidden w)‖ ≤ |τ⁻¹| * ‖z - w‖ := by
    calc
      ‖-(τ⁻¹) • (rnnHidden z - rnnHidden w)‖ =
          |τ⁻¹| * ‖rnnHidden z - rnnHidden w‖ := by
        rw [norm_smul]
        simp [Real.norm_eq_abs]
      _ ≤ |τ⁻¹| * ‖z - w‖ :=
        mul_le_mul_of_nonneg_left (h_hidden z w) (abs_nonneg _)
  have h_A (z w : Fin (n + N) → ℝ) :
      ‖A.mulVec ((σ ∘ rnnHidden z) - (σ ∘ rnnHidden w))‖ ≤
        (matrixAbsSum A * (Lσ : ℝ)) * ‖z - w‖ := by
    calc
      ‖A.mulVec ((σ ∘ rnnHidden z) - (σ ∘ rnnHidden w))‖ ≤
          matrixAbsSum A * ‖(σ ∘ rnnHidden z) - (σ ∘ rnnHidden w)‖ :=
        norm_mulVec_le_matrixAbsSum _ _
      _ ≤ matrixAbsSum A * ((Lσ : ℝ) * ‖z - w‖) :=
        mul_le_mul_of_nonneg_left (h_sigma' z w) (matrixAbsSum_nonneg _)
      _ = (matrixAbsSum A * (Lσ : ℝ)) * ‖z - w‖ := by ring
  have h_BA (z w : Fin (n + N) → ℝ) :
      ‖(B * A).mulVec ((σ ∘ rnnHidden z) - (σ ∘ rnnHidden w))‖ ≤
        (matrixAbsSum (B * A) * (Lσ : ℝ)) * ‖z - w‖ := by
    calc
      ‖(B * A).mulVec ((σ ∘ rnnHidden z) - (σ ∘ rnnHidden w))‖ ≤
          matrixAbsSum (B * A) * ‖(σ ∘ rnnHidden z) - (σ ∘ rnnHidden w)‖ :=
        norm_mulVec_le_matrixAbsSum _ _
      _ ≤ matrixAbsSum (B * A) * ((Lσ : ℝ) * ‖z - w‖) :=
        mul_le_mul_of_nonneg_left (h_sigma' z w) (matrixAbsSum_nonneg _)
      _ = (matrixAbsSum (B * A) * (Lσ : ℝ)) * ‖z - w‖ := by ring
  have h_left (z w : Fin (n + N) → ℝ) :
      ‖-(τ⁻¹) • (rnnOutput z - rnnOutput w) +
        A.mulVec ((σ ∘ rnnHidden z) - (σ ∘ rnnHidden w))‖ ≤
        (|τ⁻¹| + matrixAbsSum A * (Lσ : ℝ)) * ‖z - w‖ := by
    calc
      ‖-(τ⁻¹) • (rnnOutput z - rnnOutput w) +
          A.mulVec ((σ ∘ rnnHidden z) - (σ ∘ rnnHidden w))‖ ≤
          ‖-(τ⁻¹) • (rnnOutput z - rnnOutput w)‖ +
            ‖A.mulVec ((σ ∘ rnnHidden z) - (σ ∘ rnnHidden w))‖ := norm_add_le _ _
      _ ≤ |τ⁻¹| * ‖z - w‖ + (matrixAbsSum A * (Lσ : ℝ)) * ‖z - w‖ :=
        add_le_add (h_c_output z w) (h_A z w)
      _ = (|τ⁻¹| + matrixAbsSum A * (Lσ : ℝ)) * ‖z - w‖ := by ring
  have h_right (z w : Fin (n + N) → ℝ) :
      ‖-(τ⁻¹) • (rnnHidden z - rnnHidden w) +
        (B * A).mulVec ((σ ∘ rnnHidden z) - (σ ∘ rnnHidden w))‖ ≤
        (|τ⁻¹| + matrixAbsSum (B * A) * (Lσ : ℝ)) * ‖z - w‖ := by
    calc
      ‖-(τ⁻¹) • (rnnHidden z - rnnHidden w) +
          (B * A).mulVec ((σ ∘ rnnHidden z) - (σ ∘ rnnHidden w))‖ ≤
          ‖-(τ⁻¹) • (rnnHidden z - rnnHidden w)‖ +
            ‖(B * A).mulVec ((σ ∘ rnnHidden z) - (σ ∘ rnnHidden w))‖ := norm_add_le _ _
      _ ≤ |τ⁻¹| * ‖z - w‖ + (matrixAbsSum (B * A) * (Lσ : ℝ)) * ‖z - w‖ :=
        add_le_add (h_c_hidden z w) (h_BA z w)
      _ = (|τ⁻¹| + matrixAbsSum (B * A) * (Lσ : ℝ)) * ‖z - w‖ := by ring
  let K : ℝ := |τ⁻¹| + (matrixAbsSum A + matrixAbsSum (B * A)) * (Lσ : ℝ)
  have h_left_K : |τ⁻¹| + matrixAbsSum A * (Lσ : ℝ) ≤ K := by
    have h := mul_nonneg (matrixAbsSum_nonneg (B * A)) Lσ.coe_nonneg
    dsimp [K]
    nlinarith
  have h_right_K : |τ⁻¹| + matrixAbsSum (B * A) * (Lσ : ℝ) ≤ K := by
    have h := mul_nonneg (matrixAbsSum_nonneg A) Lσ.coe_nonneg
    dsimp [K]
    nlinarith
  refine ⟨Real.toNNReal K, LipschitzWith.of_dist_le' ?_⟩
  intro z w
  rw [dist_eq_norm, dist_eq_norm, h_sub]
  refine (norm_append_le_max _ _).trans ?_
  exact max_le
    ((h_left z w).trans (mul_le_mul_of_nonneg_right h_left_K (norm_nonneg _)))
    ((h_right z w).trans (mul_le_mul_of_nonneg_right h_right_K (norm_nonneg _)))

end FunahashiNakamuraRnn
