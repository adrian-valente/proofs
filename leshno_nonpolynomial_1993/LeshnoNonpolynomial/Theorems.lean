module

public import LeshnoNonpolynomial.Threshold
public import LeshnoNonpolynomial.Necessity

/-!
# Main results

This file assembles the main theorems of the formalization of

* M. Leshno, V. Ya. Lin, A. Pinkus, and S. Schocken,
  *Multilayer Feedforward Networks With a Nonpolynomial Activation Function
  Can Approximate Any Function*, Neural Networks 6 (1993), 861–867.

For **smooth** activations the full "if and only if" characterization of
Theorem 1 is obtained (`theorem1_iff_smooth`): `Σ_n(σ)` is uniformly dense on
compacta in `C(ℝ^n)` if and only if `σ` is not a polynomial — the necessity
direction is Step 1 (`Necessity.step1_not_dense`), and the sufficiency direction
chains Step 3 (`Smooth.step3_smooth_dense`, density of `Σ₁(σ)` in `C(ℝ)`) with
Step 2 (`Reduction.step2_reduction`, lifting density from `ℝ` to `ℝ^n` via the
ridge-function density hypothesis).

For general activations in the paper's class `M` (locally bounded, piecewise
continuous), Steps 4–7 (convolution with mollifiers, Baire category on the
Fréchet space `C₀^∞`, and distribution theory) are required; Step 4 is
formalized for continuous `σ` in `Convolution.step4_convolution_continuous`,
and the remaining steps are documented as future work in the project README.
-/

@[expose] public section

namespace LeshnoNonpolynomial

open Set Filter Polynomial
open scoped Topology ContDiff

/-- **Theorem 1 (sufficiency, smooth case).** If `σ` is smooth and not a
polynomial, and the ridge class `V` is dense in `C(ℝ^n)` (the external
ridge-function density theorem cited by the paper), then `Σ_n(σ)` is uniformly
dense on compacta in `C(ℝ^n)`. -/
theorem theorem1_sufficient_smooth {n : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσnp : ¬ IsPolynomial σ)
    (hridge : UniformDenseOnCompacta (ridgeClass (n := n) : Set ((Fin n → ℝ) → ℝ))
      continuousClass) :
    UniformDenseOnCompacta (networkSpan (n := n) σ : Set ((Fin n → ℝ) → ℝ))
      continuousClass :=
  step2_reduction hridge (step3_smooth_dense hσ hσnp)

/-- **Theorem 1 (smooth case, if and only if).** For `n ≥ 1` and smooth `σ`,
`Σ_n(σ)` is uniformly dense on compacta in `C(ℝ^n)` if and only if `σ` is not
a polynomial — assuming the ridge-function density hypothesis for the
sufficiency direction. -/
theorem theorem1_iff_smooth {n : ℕ} [NeZero n] {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hridge : UniformDenseOnCompacta (ridgeClass (n := n) : Set ((Fin n → ℝ) → ℝ))
      continuousClass) :
    UniformDenseOnCompacta (networkSpan (n := n) σ : Set ((Fin n → ℝ) → ℝ))
      continuousClass ↔ ¬ IsPolynomial σ := by
  constructor
  · intro hdense hpoly
    rcases hpoly with ⟨p, hp⟩
    have hn : 0 < n := NeZero.pos n
    let i : Fin n := ⟨0, hn⟩
    exact step1_not_dense i p hp hdense
  · intro hσnp
    exact theorem1_sufficient_smooth hσ hσnp hridge

end LeshnoNonpolynomial
