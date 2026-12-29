module

public import LeshnoNonpolynomial.Convolution

/-!
# The role of the threshold (Section 5 of the paper)

This file formalizes the counterexample from Section 5 of

* M. Leshno, V. Ya. Lin, A. Pinkus, and S. Schocken,
  *Multilayer Feedforward Networks With a Nonpolynomial Activation Function
  Can Approximate Any Function*, Neural Networks 6 (1993), 861–867,

showing that the threshold parameter `θ` in `σ(w·x + θ)` is essential: without
it, even a continuous bounded nonconstant nonpolynomial activation such as
`sin` fails to be universal.  Indeed, every function in
`span {sin(w·x) : w ∈ ℝ}` is odd, hence vanishes at `0`, so `cos` (with
`cos 0 = 1`) cannot be approximated on the compact set `{0}`.
-/

@[expose] public section

namespace LeshnoNonpolynomial

open Set Filter Polynomial
open scoped Topology ContDiff

/-- The span of threshold-free generators `x ↦ σ(w * x)` (no bias parameter).
Section 5 of the paper shows this smaller class is not dense in general. -/
def networkSpanNoThreshold (σ : ℝ → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {f | ∃ (w : ℝ), f = fun x => σ (w * x)}

/-- `IsOdd f` means `f (-x) = -f x` for all `x`. -/
def IsOdd (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = -f x

/-- Every function in the threshold-free span of `sin` is odd. -/
theorem isOdd_mem_networkSpanNoThreshold_sin {f : ℝ → ℝ}
    (hf : f ∈ networkSpanNoThreshold Real.sin) : IsOdd f := by
  refine Submodule.span_induction (p := fun f _ => IsOdd f) ?_ ?_ ?_ ?_ hf
  · intro f' hf'
    rcases hf' with ⟨w, rfl⟩
    intro x
    dsimp
    rw [show w * (-x) = -(w * x) by ring, Real.sin_neg]
  · intro x
    simp
  · intro f₁ f₂ _ _ ih₁ ih₂ x
    simp only [Pi.add_apply]
    rw [ih₁ x, ih₂ x]
    ring
  · intro c f' _ ih x
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ih x]
    ring

/-- An odd function vanishes at `0`. -/
theorem IsOdd.apply_zero {f : ℝ → ℝ} (hf : IsOdd f) : f 0 = 0 := by
  have h := hf 0
  simp at h
  linarith

/-- **Section 5 counterexample.** Without the threshold parameter, the span of
`{sin(w·x) : w ∈ ℝ}` is not uniformly dense on compacta in `C(ℝ)`: every
function in it is odd, hence vanishes at `0`, while `cos 0 = 1`. -/
theorem threshold_counterexample_sin :
    ¬ UniformDenseOnCompacta1 (networkSpanNoThreshold Real.sin : Set (ℝ → ℝ))
      continuousClass1 := by
  intro hdense
  let K : Set ℝ := {0}
  have hK : IsCompact K := isCompact_singleton
  rcases hdense K hK Real.cos Real.continuous_cos (1 / 2) (by norm_num) with
    ⟨f, hf_mem, hf_approx⟩
  have hf0 : f 0 = 0 := IsOdd.apply_zero (isOdd_mem_networkSpanNoThreshold_sin hf_mem)
  have happrox := hf_approx 0 (by simp [K])
  rw [hf0, Real.cos_zero] at happrox
  norm_num at happrox

end LeshnoNonpolynomial
