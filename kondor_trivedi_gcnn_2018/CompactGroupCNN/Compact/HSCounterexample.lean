module

public import Mathlib
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Compact.RegularRepresentation
public import TauCeti.RepresentationTheory.Compact.Circle
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Projection
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
public import CompactGroupCNN.Core.Basic

@[expose] public section

namespace CompactGroupCNN.Compact

open MeasureTheory TauCeti AddCircle
open scoped ENNReal

/-!
# Hilbert–Schmidt counterexample on the circle group

This module gives a concrete circle-group proof that the Hilbert–Schmidt condition is essential
for the L²-filter converse. Taking `G = Multiplicative (AddCircle T)` with `[Fact (0 < T)]`, we
show:

1. `L²(G)` is infinite-dimensional (via the Fourier basis indexed by `ℤ`).
2. The identity on `L²(G)` has infinite Schatten `2`-gauge (it is not Hilbert–Schmidt).
3. The identity commutes with the left regular representation (it is translation-equivariant)
   and has norm `1`.
4. The identity is not the integral operator of any L² product kernel.
5. Consequently, there is no L² convolution filter `χ` representing the identity.

This exhibits a concrete bounded, translation-equivariant, non-Hilbert–Schmidt operator (the
identity on `L²` of the circle) that admits no L² convolution filter, showing that the
Hilbert–Schmidt hypothesis in the group HS converse cannot be dropped.
-/

variable (T : ℝ) [Fact (0 < T)]

/-- The circle group `Multiplicative (AddCircle T)` as a compact multiplicative group. -/
abbrev CircleGroup := Multiplicative (AddCircle T)

noncomputable section

/-! ### Target (1): `L²` of the circle group is not finite-dimensional -/

/-- **`L²` of the circle group is infinite-dimensional.** The Fourier basis
`AddCircle.fourierBasis` is a Hilbert basis indexed by `ℤ`, which is infinite, so by
`HilbertBasis.infinite_iff_not_finiteDimensional` the space is not finite-dimensional. -/
theorem not_finiteDimensional_Lp_two_circleGroup :
    ¬ FiniteDimensional ℂ (Lp ℂ 2 (haarProb (CircleGroup T))) := by
  rw [TauCeti.haarProb_eq_haarAddCircle (T := T)]
  have h_basis : HilbertBasis ℤ ℂ (Lp ℂ 2 (@haarAddCircle T _)) :=
    AddCircle.fourierBasis (T := T)
  exact (h_basis.infinite_iff_not_finiteDimensional.mp inferInstance)

/-! ### Target (2): The identity is not Hilbert–Schmidt -/

/-- **The identity on `L²(circle)` has infinite Schatten `2`-gauge.** By
`schattenGauge_id_of_not_finiteDimensional` applied to the infinite-dimensionality from
target (1). -/
theorem schattenGauge_two_id_circleGroup :
    schattenGauge 2 (ContinuousLinearMap.id ℂ (Lp ℂ 2 (haarProb (CircleGroup T)))) = ∞ :=
  schattenGauge_id_of_not_finiteDimensional 2 (not_finiteDimensional_Lp_two_circleGroup T)

/-! ### Target (3): The identity is translation-equivariant -/

/-- **The identity commutes with the left regular representation** for every group element:
`id ∘ λ(g) = λ(g) ∘ id`. This is immediate from the identity laws for composition. -/
theorem id_commutes_leftRegularLp_circleGroup (g : CircleGroup T) :
    ContinuousLinearMap.id ℂ (Lp ℂ 2 (haarProb (CircleGroup T))) ∘L
      (leftRegularLp ℂ (CircleGroup T) g) =
    (leftRegularLp ℂ (CircleGroup T) g) ∘L
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (haarProb (CircleGroup T))) := by
  simp

/-- **The identity on `L²(circle)` has operator norm `1`.** -/
theorem norm_id_circleGroup :
    ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (haarProb (CircleGroup T)))‖ = 1 := by
  set μ := haarProb (CircleGroup T) with hμ
  have hp_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  set x := Lp.const 2 μ (1 : ℂ) with hx
  have hx_norm : ‖x‖ = 1 := by
    rw [hx, Lp.norm_const (p := 2) (μ := μ) (c := (1 : ℂ)) hp_zero]
    simp
  have hx_ne_zero : ‖x‖ ≠ 0 := by rw [hx_norm]; norm_num
  apply le_antisymm ContinuousLinearMap.norm_id_le
  have h := (ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)).ratio_le_opNorm x
  rw [ContinuousLinearMap.id_apply] at h
  rw [div_self hx_ne_zero] at h
  exact h

/-! ### Target (4): No L² product kernel represents the identity -/

/-- **There is no L² product kernel `K` whose integral operator is the identity** on
`L²(circle)`. This follows from `not_exists_integralOperatorL2_eq_id_of_not_finiteDimensional`
applied to the infinite-dimensionality from target (1). -/
theorem not_exists_integralOperatorL2_eq_id_circleGroup :
    ¬∃ K : Lp ℂ 2 ((haarProb (CircleGroup T)).prod (haarProb (CircleGroup T))),
      integralOperatorL2 (haarProb (CircleGroup T)) (haarProb (CircleGroup T)) K =
      ContinuousLinearMap.id ℂ _ :=
  not_exists_integralOperatorL2_eq_id_of_not_finiteDimensional
    (not_finiteDimensional_Lp_two_circleGroup T)

/-! ### Target (5): No L² convolution filter represents the identity -/

/-- The map `(x, y) ↦ y⁻¹ * x` from `G × G` to `G` is measure-preserving from the product
Haar measure to the Haar measure. This is the same construction used in
`CompactGroupCNN.Compact.GroupHSConverse`. -/
theorem measurePreserving_inv_mul_circleGroup :
    MeasurePreserving (fun p : CircleGroup T × CircleGroup T => p.2⁻¹ * p.1)
      ((haarProb (CircleGroup T)).prod (haarProb (CircleGroup T)))
      (haarProb (CircleGroup T)) := by
  have hswap := measurePreserving_prod_inv_mul_swap
    (haarProb (CircleGroup T)) (haarProb (CircleGroup T))
  have hsnd := measurePreserving_snd (μ := haarProb (CircleGroup T))
    (ν := haarProb (CircleGroup T))
  have hcomp := hsnd.comp hswap
  simpa [Function.comp_def] using hcomp

/-- **There is no L² convolution filter representing the identity.** There is no `χ : G → ℂ`
with `MemLp χ 2 (haarProb G)` such that the identity is the integral operator of the
convolution kernel `(x, y) ↦ χ (y⁻¹ * x)`. The proof bridges to target (4) via
`isKernelOperatorL2_iff_of_memLp`: if such a `χ` existed, the product kernel
`K(x, y) = χ(y⁻¹ * x)` would be square-integrable (by `MemLp.comp_measurePreserving` and the
measure-preserving property above), and `isKernelOperatorL2_iff_of_memLp` would make the
identity equal to `integralOperatorL2` of that kernel, contradicting target (4). -/
theorem not_exists_memLp_isKernelOperatorL2_id_circleGroup :
    ¬∃ χ : CircleGroup T → ℂ, MemLp χ 2 (haarProb (CircleGroup T)) ∧
      IsKernelOperatorL2 (ContinuousLinearMap.id ℂ (Lp ℂ 2 (haarProb (CircleGroup T))))
        (fun p : CircleGroup T × CircleGroup T => χ (p.2⁻¹ * p.1)) := by
  rintro ⟨χ, hχ_mem, hχ_kernel⟩
  set K : CircleGroup T × CircleGroup T → ℂ := fun p => χ (p.2⁻¹ * p.1) with hK_def
  have hK_mem : MemLp K 2 ((haarProb (CircleGroup T)).prod (haarProb (CircleGroup T))) := by
    rw [hK_def]
    exact hχ_mem.comp_measurePreserving (measurePreserving_inv_mul_circleGroup T)
  have h_eq := ((isKernelOperatorL2_iff_of_memLp hK_mem).mp hχ_kernel)
  apply not_exists_integralOperatorL2_eq_id_circleGroup T
  exact ⟨hK_mem.toLp K, h_eq.symm⟩

end

end CompactGroupCNN.Compact
