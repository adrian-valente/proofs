module

public import CybenkoApproximation.Decision
public import CybenkoApproximation.Discriminatory
public import CybenkoApproximation.Representation

/-!
# Cybenko's main Theorems 2 and 3

This module specializes the general density and decision-approximation results
to continuous sigmoidal activations.
-/

@[expose] public section

namespace CybenkoApproximation

open MeasureTheory

variable {n : ℕ}

/-- **Cybenko's Theorem 2.** Finite network sums with a continuous sigmoidal
activation are dense in `C(unitCube n, ℝ)` under the uniform norm. -/
theorem dense_networkSubmoduleOnCube_of_continuous_sigmoidal
    {σ : ℝ → ℝ} (hsig : IsSigmoidal σ) (hcont : Continuous σ) :
    Dense (networkSubmoduleOnCube σ n hcont : Set C(unitCube n, ℝ)) :=
  dense_networkSubmoduleOnCube_of_discriminatory hcont
    (isDiscriminatoryOnCube_of_continuous_sigmoidal hsig hcont)

/-- The explicit uniform-approximation form of Cybenko's Theorem 2. -/
theorem exists_finiteNetworkOnCube_approx_of_continuous_sigmoidal
    {σ : ℝ → ℝ} (hsig : IsSigmoidal σ) (hcont : Continuous σ)
    (f : C(unitCube n, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (v : Fin N → ℝ) (y : Fin N → Fin n → ℝ) (θ : Fin N → ℝ),
      ‖f - finiteNetworkOnCube σ hcont v y θ‖ < ε :=
  exists_finiteNetworkOnCube_approx hcont
    (dense_networkSubmoduleOnCube_of_continuous_sigmoidal hsig hcont) f hε

/-- **Cybenko's Theorem 3**, in a stronger bounded-measurable form. For every
bounded measurable target, a continuous sigmoidal network approximates it
uniformly on a measurable set of volume at least `1 - ε`. Finite measurable
partition decision functions are a special case. -/
theorem exists_finiteNetworkOnCube_approx_on_large_set_of_continuous_sigmoidal
    {σ : ℝ → ℝ} (hsig : IsSigmoidal σ) (hcont : Continuous σ)
    (f : unitCube n → ℝ) (hf_bounded : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hf_meas : Measurable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (v : Fin N → ℝ) (y : Fin N → Fin n → ℝ) (θ : Fin N → ℝ)
      (D : Set (unitCube n)),
      MeasurableSet D ∧ (volume : Measure (unitCube n)).real D ≥ 1 - ε ∧
      ∀ x ∈ D, |finiteNetworkOnCube σ hcont v y θ x - f x| < ε :=
  exists_finiteNetworkOnCube_approx_on_large_set hcont
    (dense_networkSubmoduleOnCube_of_continuous_sigmoidal hsig hcont)
    f hf_bounded hf_meas hε

end CybenkoApproximation
