module

public import CybenkoApproximation.Density
public import CybenkoApproximation.Measure
public import CybenkoApproximation.RieszKantorovich

/-!
# Signed Riesz representation and Cybenko's Theorem 1

This module combines the Riesz–Kantorovich positive decomposition with the
positive Riesz–Markov–Kakutani theorem to represent every continuous linear
functional on `C(unitCube n, ℝ)` by a signed measure. It then proves Theorem 1:
discriminativity of a continuous activation implies uniform density of its
finite network sums.
-/

@[expose] public section

namespace CybenkoApproximation

open MeasureTheory

variable {n : ℕ}

local instance compactSpaceUnitCubeRepresentation : CompactSpace (unitCube n) :=
  isCompact_iff_compactSpace.mp (isCompact_unitCube n)

/-- Every continuous linear functional on continuous functions on the unit cube
is represented by integration against a finite signed Borel measure. -/
theorem signedRieszRepresentation_unitCube (n : ℕ) : SignedRieszRepresentation n := by
  intro L
  exact signedRieszRepresentation_of_positive_decomposition
    (X := unitCube n) (fun L => exists_positive_decomposition L) L

/-- **Cybenko's Theorem 1.** A continuous discriminatory activation gives a
dense submodule of finite network sums in `C(unitCube n, ℝ)`. -/
theorem dense_networkSubmoduleOnCube_of_discriminatory
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hdisc : IsDiscriminatoryOnCube σ n) :
    Dense (networkSubmoduleOnCube σ n hσ : Set C(unitCube n, ℝ)) := by
  apply dense_networkSubmoduleOnCube_of_forall_dual_eq_zero hσ
  intro L hL
  exact dual_annihilator_of_signedRiesz_and_discriminatory σ hσ n
    (signedRieszRepresentation_unitCube n) hdisc L
    (annihilates_networkSubmoduleOnCube_of_annihilates_ridgeOnCube hσ L hL)

/-- The explicit uniform-approximation form of Cybenko's Theorem 1. -/
theorem exists_finiteNetworkOnCube_approx_of_discriminatory
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hdisc : IsDiscriminatoryOnCube σ n)
    (f : C(unitCube n, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (v : Fin N → ℝ) (y : Fin N → Fin n → ℝ) (θ : Fin N → ℝ),
      ‖f - finiteNetworkOnCube σ hσ v y θ‖ < ε :=
  exists_finiteNetworkOnCube_approx hσ
    (dense_networkSubmoduleOnCube_of_discriminatory hσ hdisc) f hε

end CybenkoApproximation
