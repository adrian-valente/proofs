module

public import LeshnoNonpolynomial.Smooth

/-!
# Step 2: reduction from `ℝ^n` to `ℝ`

This file formalizes Step 2 of the proof of Theorem 1 of

* M. Leshno, V. Ya. Lin, A. Pinkus, and S. Schocken,
  *Multilayer Feedforward Networks With a Nonpolynomial Activation Function
  Can Approximate Any Function*, Neural Networks 6 (1993), 861–867.

**Step 2** states: if `Σ₁(σ)` is dense in `C(ℝ)`, then `Σ_n(σ)` is dense in
`C(ℝ^n)`.  The proof approximates a target `g ∈ C(ℝ^n)` by a finite sum of
ridge functions `∑ᵢ fᵢ(aᵢ·x)` (density of the ridge class `V` — an external
result the paper cites from Vostrecov–Kreines (1961) and Lin–Pinkus, taken
here as the explicit hypothesis `hridge`), then approximates each profile `fᵢ`
on the compact image `aᵢ(K)` by an element of `Σ₁(σ)`, and lifts the result
back to `ℝ^n` via `lift_mem_networkSpan`.
-/

@[expose] public section

namespace LeshnoNonpolynomial

open Set Filter Polynomial
open scoped Topology ContDiff

/-- **Lifting lemma.** If `f ∈ Σ₁(σ)` and `a : Fin n → ℝ` is a direction, then
the lifted function `x ↦ f(a·x)` lies in `Σ_n(σ)`: a generator `σ(w·y + θ)`
lifts to the generator `σ((w·a)·x + θ)`. -/
theorem lift_mem_networkSpan {n : ℕ} {σ : ℝ → ℝ} (a : Fin n → ℝ) {f : ℝ → ℝ}
    (hf : f ∈ networkSpan1 σ) : (fun x => f (affineMap a 0 x)) ∈ networkSpan (n := n) σ := by
  refine Submodule.span_induction
    (p := fun f _ => (fun x => f (affineMap a 0 x)) ∈ networkSpan (n := n) σ) ?_ ?_ ?_ ?_ hf
  · intro f' hf'
    rcases hf' with ⟨w, θ, rfl⟩
    have heq : (fun x => networkFun1 σ w θ (affineMap a 0 x)) = networkFun σ (w • a) θ := by
      ext x
      simp only [networkFun1, networkFun, affineMap_apply, Pi.smul_apply, smul_eq_mul, add_zero]
      congr 1
      rw [Finset.mul_sum]
      refine congrArg (· + θ) (Finset.sum_congr rfl fun i _ => ?_)
      ring
    rw [heq]
    exact networkFun_mem_networkSpan σ (w • a) θ
  · have heq : (fun x => (0 : ℝ → ℝ) (affineMap a 0 x)) = (0 : (Fin n → ℝ) → ℝ) := by
      ext x
      simp
    rw [heq]
    exact (networkSpan (n := n) σ).zero_mem
  · intro f₁ f₂ _ _ ih₁ ih₂
    have heq : (fun x => (f₁ + f₂) (affineMap a 0 x)) =
        (fun x => f₁ (affineMap a 0 x)) + (fun x => f₂ (affineMap a 0 x)) := by
      ext x
      simp [Pi.add_apply]
    rw [heq]
    exact (networkSpan (n := n) σ).add_mem ih₁ ih₂
  · intro c f' _ ih
    have heq : (fun x => (c • f') (affineMap a 0 x)) = c • (fun x => f' (affineMap a 0 x)) := by
      ext x
      simp [Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact (networkSpan (n := n) σ).smul_mem c ih

/-- **Step 2 of the proof of Theorem 1.** If `Σ₁(σ)` is uniformly dense on
compacta in `C(ℝ)`, and the ridge class `V` is uniformly dense on compacta in
`C(ℝ^n)` (the external ridge-function density theorem cited by the paper), then
`Σ_n(σ)` is uniformly dense on compacta in `C(ℝ^n)`. -/
theorem step2_reduction {n : ℕ} {σ : ℝ → ℝ}
    (hridge : UniformDenseOnCompacta (ridgeClass (n := n) : Set ((Fin n → ℝ) → ℝ)) continuousClass)
    (h1 : UniformDenseOnCompacta1 (networkSpan1 σ : Set (ℝ → ℝ)) continuousClass1) :
    UniformDenseOnCompacta (networkSpan (n := n) σ : Set ((Fin n → ℝ) → ℝ)) continuousClass := by
  intro K hK g hg ε hε
  rcases hridge K hK g hg (ε / 2) (by linarith) with ⟨r, hr_mem, hr_approx⟩
  have h_approx_ridge : ∀ r ∈ ridgeClass (n := n), ∀ (K' : Set (Fin n → ℝ)), IsCompact K' →
      ∀ ε' > 0, ∃ f ∈ networkSpan (n := n) σ, ∀ x ∈ K', |f x - r x| < ε' := by
    intro r hr
    refine Submodule.span_induction
      (p := fun r _ => ∀ (K' : Set (Fin n → ℝ)), IsCompact K' → ∀ ε' > 0,
        ∃ f ∈ networkSpan (n := n) σ, ∀ x ∈ K', |f x - r x| < ε') ?_ ?_ ?_ ?_ hr
    · intro r' hr'
      rcases hr' with ⟨a, g₀, hg₀, rfl⟩
      intro K' hK' ε' hε'
      let K'₀ : Set ℝ := affineMap a 0 '' K'
      have hK'₀ : IsCompact K'₀ := hK'.image (continuous_affineMap a 0)
      rcases h1 K'₀ hK'₀ g₀ hg₀ ε' hε' with ⟨f₁, hf₁_mem, hf₁_approx⟩
      have h_lift : (fun x => f₁ (affineMap a 0 x)) ∈ networkSpan (n := n) σ :=
        lift_mem_networkSpan a hf₁_mem
      refine ⟨fun x => f₁ (affineMap a 0 x), h_lift, fun x hx => ?_⟩
      exact hf₁_approx (affineMap a 0 x) ⟨x, hx, rfl⟩
    · intro K' hK' ε' hε'
      refine ⟨0, (networkSpan (n := n) σ).zero_mem, fun x _ => ?_⟩
      simp [hε']
    · intro r₁ r₂ _ _ ih₁ ih₂ K' hK' ε' hε'
      rcases ih₁ K' hK' (ε' / 2) (by linarith) with ⟨f₁, hf₁, h₁⟩
      rcases ih₂ K' hK' (ε' / 2) (by linarith) with ⟨f₂, hf₂, h₂⟩
      refine ⟨f₁ + f₂, (networkSpan (n := n) σ).add_mem hf₁ hf₂, fun x hx => ?_⟩
      have h1x := h₁ x hx
      have h2x := h₂ x hx
      simp only [Pi.add_apply]
      calc
        |(f₁ x + f₂ x) - (r₁ x + r₂ x)| = |(f₁ x - r₁ x) + (f₂ x - r₂ x)| := by congr 1; ring
        _ ≤ |f₁ x - r₁ x| + |f₂ x - r₂ x| := abs_add_le _ _
        _ < ε' / 2 + ε' / 2 := add_lt_add h1x h2x
        _ = ε' := by ring
    · intro c r' _ ih K' hK' ε' hε'
      by_cases hc : c = 0
      · subst c
        refine ⟨0, (networkSpan (n := n) σ).zero_mem, fun x _ => ?_⟩
        simp [hε']
      rcases ih K' hK' (ε' / |c|) (div_pos hε' (abs_pos.mpr hc)) with ⟨f, hf, h⟩
      refine ⟨c • f, (networkSpan (n := n) σ).smul_mem c hf, fun x hx => ?_⟩
      have hx' := h x hx
      simp only [Pi.smul_apply, smul_eq_mul]
      calc
        |c * f x - c * r' x| = |c| * |f x - r' x| := by rw [← mul_sub, abs_mul]
        _ < |c| * (ε' / |c|) := mul_lt_mul_of_pos_left hx' (abs_pos.mpr hc)
        _ = ε' := by field_simp [abs_ne_zero.mpr hc]
  rcases h_approx_ridge r hr_mem K hK (ε / 2) (by linarith) with ⟨f, hf_mem, hf_approx⟩
  refine ⟨f, hf_mem, fun x hx => ?_⟩
  have h1 := hf_approx x hx
  have h2 := hr_approx x hx
  calc
    |f x - g x| = |(f x - r x) + (r x - g x)| := by congr 1; ring
    _ ≤ |f x - r x| + |r x - g x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

end LeshnoNonpolynomial
