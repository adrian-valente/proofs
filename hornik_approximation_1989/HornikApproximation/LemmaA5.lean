module

public import HornikApproximation.Basic
public import HornikApproximation.Squashing
public import HornikApproximation.StoneWeierstrass
public import HornikApproximation.Approximation
public import HornikApproximation.CosineSquasher

/-!
# Lemma A.5: `Σ'(Ψ)` is uniformly dense on compacta in `C'`

This file proves Lemma A.5 from Hornik, Stinchcombe & White (1989).
The proof uses Lemma A.4 from `CosineSquasher.lean`.
-/

@[expose] public section

namespace HornikApproximation

open Filter Set Metric
open scoped Topology

/-! ## Trigonometric polynomials -/

/-- A **trigonometric polynomial** on `ℝ^r`: a finite sum of the form
`Σ_j β_j · cos(A_j(x))` where each `A_j` is an affine map on `ℝ^r`. -/
def trigPolyClass (r : ℕ) : Set ((Fin r → ℝ) → ℝ) :=
  {f | ∃ (N : ℕ) (β : Fin N → ℝ) (w : Fin N → Fin r → ℝ) (b : Fin N → ℝ),
    f = fun x => ∑ j, β j * Real.cos (affineMap (w j) (b j) x)}

/-- The constant function 1 is a trigonometric polynomial (since cos(0) = 1). -/
theorem one_mem_trigPolyClass (r : ℕ) :
    (fun _ : Fin r → ℝ => (1 : ℝ)) ∈ trigPolyClass r := by
  refine ⟨1, fun _ => 1, fun _ _ => 0, fun _ => 0, ?_⟩
  ext x; simp [affineMap]

/-- `trigPolyClass` is closed under addition. -/
theorem trigPolyClass_add {r : ℕ} {f g : (Fin r → ℝ) → ℝ}
    (hf : f ∈ trigPolyClass r) (hg : g ∈ trigPolyClass r) : f + g ∈ trigPolyClass r := by
  rcases hf with ⟨N₁, β₁, w₁, b₁, rfl⟩
  rcases hg with ⟨N₂, β₂, w₂, b₂, rfl⟩
  refine ⟨N₁ + N₂, Fin.addCases β₁ β₂, Fin.addCases w₁ w₂, Fin.addCases b₁ b₂, ?_⟩
  ext x
  simp [Fin.sum_univ_add, Pi.add_apply]

/-- `trigPolyClass` is closed under scalar multiplication. -/
theorem trigPolyClass_smul {r : ℕ} (c : ℝ) {f : (Fin r → ℝ) → ℝ}
    (hf : f ∈ trigPolyClass r) : c • f ∈ trigPolyClass r := by
  rcases hf with ⟨N, β, w, b, rfl⟩
  refine ⟨N, fun j => c * β j, w, b, ?_⟩
  ext x
  simp [Finset.mul_sum, smul_eq_mul, mul_assoc]

/-- Multiplying a trigonometric polynomial by a single cosine of an affine map
yields another trigonometric polynomial.

Uses the identity `cos(a)·cos(b) = (cos(a+b) + cos(a-b))/2`.
The new index type is `Fin N ⊕ Fin N`, converted to `Fin (N+N)` via `finSumFinEquiv`. -/
theorem trigPolyClass_mul_cos_affine {r : ℕ} {f : (Fin r → ℝ) → ℝ}
    (hf : f ∈ trigPolyClass r) (w : Fin r → ℝ) (b : ℝ) :
    (f * fun x => Real.cos (affineMap w b x)) ∈ trigPolyClass r := by
  rcases hf with ⟨N, β, w', b', rfl⟩
  let β_sum : Fin N ⊕ Fin N → ℝ := fun s =>
    match s with
    | Sum.inl i => β i / 2
    | Sum.inr i => β i / 2
  let w_sum : Fin N ⊕ Fin N → Fin r → ℝ := fun s =>
    match s with
    | Sum.inl i => w' i + w
    | Sum.inr i => w' i - w
  let b_sum : Fin N ⊕ Fin N → ℝ := fun s =>
    match s with
    | Sum.inl i => b' i + b
    | Sum.inr i => b' i - b
  let equiv := finSumFinEquiv (m := N) (n := N)
  refine ⟨N + N, fun k => β_sum (equiv.symm k), fun k => w_sum (equiv.symm k),
    fun k => b_sum (equiv.symm k), ?_⟩
  ext x
  -- LHS: ((fun x => ∑ i, β i * cos(A_i x)) * (fun x => cos(B x))) x
  --    = (∑ i, β i * cos(A_i x)) * cos(B x)
  -- RHS: ∑ k : Fin (N+N), β_sum(equiv.symm k) * cos(affineMap (w_sum(equiv.symm k)) (b_sum(equiv.symm k)) x)
  -- Step 1: Rewrite RHS using the equivalence to sum over Fin N ⊕ Fin N
  have hRHS : (∑ k : Fin (N + N), (β_sum (equiv.symm k)) *
      Real.cos (affineMap (w_sum (equiv.symm k)) (b_sum (equiv.symm k)) x)) =
      (∑ s : Fin N ⊕ Fin N, β_sum s * Real.cos (affineMap (w_sum s) (b_sum s) x)) := by
    rw [Fintype.sum_equiv equiv.symm (fun k => β_sum (equiv.symm k) *
      Real.cos (affineMap (w_sum (equiv.symm k)) (b_sum (equiv.symm k)) x))
      (fun s => β_sum s * Real.cos (affineMap (w_sum s) (b_sum s) x)) (fun s => by simp)]
  rw [hRHS]
  -- Step 2: Split the sum over Fin N ⊕ Fin N into two sums over Fin N.
  -- After this rewrite and beta-reduction, RHS becomes:
  -- ∑ i, ((β i / 2) * cos(affineMap (w' i + w) (b' i + b) x) +
  --       (β i / 2) * cos(affineMap (w' i - w) (b' i - b) x))
  rw [Fintype.sum_sum_type]
  simp [β_sum, w_sum, b_sum]
  -- Step 3: Expand LHS: (∑ i, β i * cos(A_i x)) * cos(B x) = ∑ i, (β i * cos(A_i x)) * cos(B x)
  rw [Finset.sum_mul]
  -- Step 4: Combine RHS into a single sum
  rw [← Finset.sum_add_distrib]
  -- Now both sides are single sums over Fin N
  -- Step 5: Both sides are sums over Fin N; use sum_congr
  refine Finset.sum_congr rfl fun i _ => ?_
  -- Goal: (β i * cos(A_i x)) * cos(B x) = (β i / 2) * cos((A_i+B) x) + (β i / 2) * cos((A_i-B) x)
  have hcos := cos_mul_cos (affineMap (w' i) (b' i) x) (affineMap w b x)
  have h_add : affineMap (w' i) (b' i) x + affineMap w b x =
      affineMap (w' i + w) (b' i + b) x := by
    dsimp [affineMap]
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  have h_sub : affineMap (w' i) (b' i) x - affineMap w b x =
      affineMap (w' i - w) (b' i - b) x := by
    dsimp [affineMap]
    simp [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [h_add, h_sub] at hcos
  calc
    (β i * Real.cos (affineMap (w' i) (b' i) x)) * Real.cos (affineMap w b x)
        = β i * (Real.cos (affineMap (w' i) (b' i) x) * Real.cos (affineMap w b x)) := by ring
    _ = β i * ((Real.cos (affineMap (w' i + w) (b' i + b) x) +
          Real.cos (affineMap (w' i - w) (b' i - b) x)) / 2) := by rw [hcos]
    _ = (β i / 2) * Real.cos (affineMap (w' i + w) (b' i + b) x) +
        (β i / 2) * Real.cos (affineMap (w' i - w) (b' i - b) x) := by ring

/-- Every function in `ΣΠ'(cos)` is a trigonometric polynomial.
Products of cosines are expanded into sums using `cos_mul_cos` repeatedly. -/
theorem sigmaPiClass_cos_subset_trigPolyClass {r : ℕ} {f : (Fin r → ℝ) → ℝ}
    (hf : f ∈ sigmaPiClass Real.cos r) : f ∈ trigPolyClass r := by
  rcases hf with ⟨N, β, l, w, b, rfl⟩
  unfold sigmaPiNetworkAffine sigmaPiNetwork
  have h_inner : ∀ j : Fin N,
      (fun x => ∏ k : Fin (l j), Real.cos (affineMap (w j k) (b j k) x)) ∈ trigPolyClass r := by
    intro j
    have h_prod_eq : (fun x => ∏ k : Fin (l j), Real.cos (affineMap (w j k) (b j k) x)) =
        (fun x => ∏ k ∈ (Finset.univ : Finset (Fin (l j))),
          Real.cos (affineMap (w j k) (b j k) x)) := by
      ext x; simp
    rw [h_prod_eq]
    refine Finset.induction_on Finset.univ ?_ ?_
    · simpa using one_mem_trigPolyClass r
    · intro k s hks ih
      have h_mul := trigPolyClass_mul_cos_affine ih (w j k) (b j k)
      have h_eq : (fun x => ∏ k ∈ insert k s, Real.cos (affineMap (w j k) (b j k) x)) =
          ((fun x => ∏ k ∈ s, Real.cos (affineMap (w j k) (b j k) x)) *
           (fun x => Real.cos (affineMap (w j k) (b j k) x))) := by
        ext x
        simp [Finset.prod_insert hks, Pi.mul_apply, mul_comm]
      rw [h_eq]
      exact h_mul
  have h_terms : ∀ j : Fin N,
      (fun x => β j * (∏ k : Fin (l j), Real.cos (affineMap (w j k) (b j k) x))) ∈
        trigPolyClass r := by
    intro j
    have h_smul := trigPolyClass_smul (β j) (h_inner j)
    have h_eq : (fun x => β j * (∏ k : Fin (l j), Real.cos (affineMap (w j k) (b j k) x))) =
        (β j • (fun x => ∏ k : Fin (l j), Real.cos (affineMap (w j k) (b j k) x))) := by
      ext x
      simp [Pi.smul_apply, smul_eq_mul]
    rw [h_eq]
    exact h_smul
  have h_sum : (fun x => ∑ j : Fin N, β j * (∏ k : Fin (l j),
      Real.cos (affineMap (w j k) (b j k) x))) ∈ trigPolyClass r := by
    have h_sum_eq : (fun x => ∑ j : Fin N, β j * (∏ k : Fin (l j),
        Real.cos (affineMap (w j k) (b j k) x))) =
        (fun x => ∑ j ∈ (Finset.univ : Finset (Fin N)),
          β j * (∏ k : Fin (l j), Real.cos (affineMap (w j k) (b j k) x))) := by
      ext x; simp
    rw [h_sum_eq]
    refine Finset.induction_on Finset.univ ?_ ?_
    · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
      ext x; simp
    · intro j s hjs ih
      have h_add := trigPolyClass_add (h_terms j) ih
      have h_eq : (fun x => ∑ j ∈ insert j s, β j * (∏ k : Fin (l j),
          Real.cos (affineMap (w j k) (b j k) x))) =
          ((fun x => β j * (∏ k : Fin (l j), Real.cos (affineMap (w j k) (b j k) x))) +
           (fun x => ∑ j ∈ s, β j * (∏ k : Fin (l j),
             Real.cos (affineMap (w j k) (b j k) x)))) := by
        ext x
        simp [Finset.sum_insert hjs, Pi.add_apply]
      rw [h_eq]
      exact h_add
  simpa using h_sum

/-- **Lemma A.5** (Hornik, Stinchcombe & White 1989).
For every squashing function `Ψ`, `Σ'(Ψ)` is uniformly dense on compacta in `C'`.

The proof uses Lemma A.4 (proved in `CosineSquasher.lean`), which states that
trigonometric polynomials can be approximated by `Σ'(Ψ)` on compacta. -/
theorem lemma_A_5 {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) (r : ℕ) :
    UniformDenseOnCompacta (sigmaClass Ψ r) (continuousClass r) := by
  intro K hK f hf ε hε
  have hf_cont : Continuous f := hf
  have hε2_pos : 0 < ε / 2 := by linarith
  -- Step 1: cos is continuous and nonconstant, so by Theorem 2.1,
  -- ΣΠ'(cos) is uniformly dense on compacta in C'.
  have h_cos_cont : Continuous Real.cos := Real.continuous_cos
  have h_cos_nonconst : ¬ ∀ a b : ℝ, Real.cos a = Real.cos b := by
    intro h
    have h0 := h 0 (Real.pi / 2)
    rw [Real.cos_zero, Real.cos_pi_div_two] at h0
    norm_num at h0
  have h_unif_cos : UniformDenseOnCompacta (sigmaPiClass Real.cos r) (continuousClass r) :=
    theorem_2_1 Real.cos h_cos_cont h_cos_nonconst r
  -- Get h ∈ ΣΠ'(cos) approximating f within ε/2 on K
  rcases h_unif_cos K hK f hf (ε / 2) hε2_pos with ⟨h, hh_mem, hh_approx⟩
  -- Step 2: h ∈ ΣΠ'(cos) implies h ∈ trigPolyClass
  have hh_trig : h ∈ trigPolyClass r := sigmaPiClass_cos_subset_trigPolyClass hh_mem
  -- Step 3: By Lemma A.4, h can be approximated by g ∈ Σ'(Ψ) within ε/2 on K.
  -- Expand the trigPolyClass membership to get the explicit sum representation,
  -- then apply lemma_A_4 directly.
  rcases hh_trig with ⟨N, β, w, b, hh_eq⟩
  -- hh_eq : h = fun x => ∑ j, β j * Real.cos (affineMap (w j) (b j) x)
  rcases lemma_A_4 hΨ β w b hK (ε := ε / 2) hε2_pos with ⟨g, hg_mem, hg_approx⟩
  -- hg_approx : ∀ x ∈ K, |g x - (∑ i, β i * Real.cos (affineMap (w i) (b i) x))| < ε / 2
  -- Using hh_eq, this is the same as |g x - h x| < ε / 2
  have hg_approx' : ∀ x ∈ K, |g x - h x| < ε / 2 := by
    intro x hx
    simpa [hh_eq] using hg_approx x hx
  -- Step 4: Combine using triangle inequality
  refine ⟨g, hg_mem, ?_⟩
  intro x hx
  have h1 : |g x - h x| < ε / 2 := hg_approx' x hx
  have h2 : |h x - f x| < ε / 2 := hh_approx x hx
  have h_triangle : |g x - f x| ≤ |g x - h x| + |h x - f x| := by
    calc
      |g x - f x| = |(g x - h x) + (h x - f x)| := by rw [sub_add_sub_cancel]
      _ ≤ |g x - h x| + |h x - f x| := abs_add_le _ _
  linarith

end HornikApproximation
