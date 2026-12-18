module

public import Mathlib
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.GroupTheory.GroupAction.Quotient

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

end CompactGroupCNN.Compact
