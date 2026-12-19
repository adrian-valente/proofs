module

public import Mathlib
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.GroupTheory.GroupAction.Quotient
public import CompactGroupCNN.Core.Basic

@[expose] public section

namespace CompactGroupCNN.Compact

open MeasureTheory

variable {G : Type*} [Group G] [MeasurableSpace G]

noncomputable def convolution (μ : Measure G) {H : Subgroup G}
    (f : G ⧸ H → ℂ) (χ : G → ℂ) (u : G) : ℂ :=
  ∫ v, f (QuotientGroup.mk (u * v⁻¹)) * χ v ∂μ

def BiInvariant (H K : Subgroup G) (χ : G → ℂ) : Prop :=
  (∀ (h : H) (g : G), χ ((h : G) * g) = χ g) ∧
    ∀ (g : G) (k : K), χ (g * (k : G)) = χ g

def IntegrableConvolution (μ : Measure G) {H : Subgroup G}
    (f : G ⧸ H → ℂ) (χ : G → ℂ) : Prop :=
  ∀ u, Integrable (fun v => f (QuotientGroup.mk (u * v⁻¹)) * χ v) μ

theorem convolution_inducedAction (μ : Measure G) {H : Subgroup G}
    (f : G ⧸ H → ℂ) (χ : G → ℂ) (g u : G) :
    convolution μ (inducedAction (G := G) g f) χ u = convolution μ f χ (g⁻¹ * u) := by
  unfold convolution inducedAction
  refine integral_congr_ae (ae_of_all μ ?_)
  intro v
  simp [MulAction.Quotient.smul_mk, mul_assoc]

theorem convolution_mul_right (μ : Measure G) [MeasurableMul G] [Measure.IsMulRightInvariant μ]
    {H K : Subgroup G} (f : G ⧸ H → ℂ) (χ : G → ℂ)
    (hχ : ∀ (g : G) (k : K), χ (g * (k : G)) = χ g) (u : G) (k : K) :
    convolution μ f χ (u * (k : G)) = convolution μ f χ u := by
  unfold convolution
  set F : G → ℂ := fun v => f (QuotientGroup.mk (u * (k : G) * v⁻¹)) * χ v
  calc
    ∫ v, f (QuotientGroup.mk (u * (k : G) * v⁻¹)) * χ v ∂μ = ∫ v, F v ∂μ := rfl
    _ = ∫ v, F (v * (k : G)) ∂μ := by
      rw [← integral_mul_right_eq_self F (k : G)]
    _ = ∫ v, f (QuotientGroup.mk (u * (k : G) * (v * (k : G))⁻¹)) * χ (v * (k : G)) ∂μ := rfl
    _ = ∫ v, f (QuotientGroup.mk (u * v⁻¹)) * χ v ∂μ := by
      refine integral_congr_ae (ae_of_all μ ?_)
      intro v
      have h2 : χ (v * (k : G)) = χ v := hχ v k
      simp [h2, mul_assoc]

theorem isMulRightInvariant_of_isHaarMeasure_of_compactSpace
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    Measure.IsMulRightInvariant μ := by
  refine ⟨fun g => ?_⟩
  have hEq := Measure.isMulInvariant_eq_smul_of_compactSpace (Measure.map (· * g) μ) μ
  have hUnivEq := congrArg (fun (ν : Measure G) => ν Set.univ) hEq
  simp [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ,
    measure_univ] at hUnivEq
  have hFactor : Measure.haarScalarFactor (Measure.map (· * g) μ) μ = 1 := by
    apply NNReal.coe_injective
    simpa using hUnivEq.symm
  rw [hEq, hFactor, one_smul]

def descendLeftCoset {K : Subgroup G} (F : G → ℂ)
    (hF : ∀ (g : G) (k : K), F (g * (k : G)) = F g) : G ⧸ K → ℂ :=
  fun q => Quotient.liftOn' q F (by
    intro a b hab
    have hmem : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.mp hab
    let k : K := ⟨a⁻¹ * b, hmem⟩
    have h := hF a k
    dsimp [k] at h
    simpa [mul_assoc] using h.symm)

omit [MeasurableSpace G] in
theorem descendLeftCoset_mk {K : Subgroup G} (F : G → ℂ)
    (hF : ∀ (g : G) (k : K), F (g * (k : G)) = F g) (g : G) :
    descendLeftCoset F hF (QuotientGroup.mk g) = F g := rfl

noncomputable def quotientConvLayer (μ : Measure G) [MeasurableMul G]
    [Measure.IsMulRightInvariant μ] {H K : Subgroup G} (f : G ⧸ H → ℂ) (χ : G → ℂ)
    (hχ : ∀ (g : G) (k : K), χ (g * (k : G)) = χ g) : G ⧸ K → ℂ :=
  descendLeftCoset (convolution μ f χ) (convolution_mul_right μ f χ hχ)

theorem quotientConvLayer_mk (μ : Measure G) [MeasurableMul G] [Measure.IsMulRightInvariant μ]
    {H K : Subgroup G} (f : G ⧸ H → ℂ) (χ : G → ℂ)
    (hχ : ∀ (g : G) (k : K), χ (g * (k : G)) = χ g) (u : G) :
    quotientConvLayer μ f χ hχ (QuotientGroup.mk u) = convolution μ f χ u := rfl

theorem quotientConvLayer_equivariant (μ : Measure G) [MeasurableMul G]
    [Measure.IsMulRightInvariant μ] {H K : Subgroup G} (χ : G → ℂ)
    (hχ : ∀ (g : G) (k : K), χ (g * (k : G)) = χ g) :
    Equivariant (G := G) (X := G ⧸ H) (Y := G ⧸ K) (R := ℂ) (S := ℂ)
      (fun f => quotientConvLayer μ f χ hχ) := by
  unfold Equivariant
  intro g f
  funext x
  refine QuotientGroup.induction_on x ?_
  intro u
  simp [quotientConvLayer_mk, inducedAction, MulAction.Quotient.smul_mk,
    convolution_inducedAction μ f χ g u]

end CompactGroupCNN.Compact
