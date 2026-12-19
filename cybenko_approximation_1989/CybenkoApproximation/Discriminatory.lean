module

public import CybenkoApproximation.DiscriminatoryFourier
public import CybenkoApproximation.DiscriminatoryLimit
public import CybenkoApproximation.Measure
public import CybenkoApproximation.Sigmoidal

/-!
# Cybenko's Lemma 1: bounded measurable sigmoidal functions are discriminatory

The proof combines scaled-sigmoid dominated convergence with Fourier uniqueness
for finite measures. It avoids the paper's interval-simple-function density
argument by using pushforward measures and measure extensionality instead.
-/

@[expose] public section

namespace CybenkoApproximation

open MeasureTheory

variable {n : ℕ}

/-- **Cybenko's Lemma 1.** Every bounded measurable sigmoidal activation is
discriminatory on the unit cube. -/
theorem isDiscriminatoryOnCube_of_bounded_measurable_sigmoidal
    {σ : ℝ → ℝ} (hσ : IsSigmoidal σ) (hmeas : Measurable σ)
    (hbound : ∃ C : ℝ, ∀ x, |σ x| ≤ C) :
    IsDiscriminatoryOnCube σ n := by
  intro μ hμ
  apply signedMeasure_eq_zero_of_halfspace_hyperplane_vanishing μ
  intro y θ
  exact halfspace_and_hyperplane_vanishing hσ hmeas hbound μ hμ y θ

/-- A continuous sigmoidal activation is discriminatory on the unit cube. -/
theorem isDiscriminatoryOnCube_of_continuous_sigmoidal
    {σ : ℝ → ℝ} (hσ : IsSigmoidal σ) (hcont : Continuous σ) :
    IsDiscriminatoryOnCube σ n :=
  isDiscriminatoryOnCube_of_bounded_measurable_sigmoidal
    hσ hcont.measurable (hσ.bounded_of_continuous hcont)

end CybenkoApproximation
