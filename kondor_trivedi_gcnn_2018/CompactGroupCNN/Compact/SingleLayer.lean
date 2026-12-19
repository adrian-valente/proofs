module

public import CompactGroupCNN.Network.Generic
public import CompactGroupCNN.Compact.Convolution

@[expose] public section

namespace CompactGroupCNN.Compact

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

structure SingleLayer (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (H K : Subgroup G) where
  μ : Measure G
  φ : (G ⧸ H → ℂ) → (G ⧸ K → ℂ)
  σ : ℂ → ℂ

namespace SingleLayer

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {H K : Subgroup G}

def toGeneric (L : SingleLayer G H K) : Layer G (G ⧸ H) (G ⧸ K) ℂ ℂ where
  φ := L.φ
  σ := L.σ

def ConvolutionalWith (L : SingleLayer G H K) (χ : G → ℂ) : Prop :=
  BiInvariant H K χ ∧
    ∀ (f : G ⧸ H → ℂ), IntegrableConvolution L.μ f χ →
      ∀ u : G, L.φ f (QuotientGroup.mk u) = convolution L.μ f χ u

def IsConvolutional (L : SingleLayer G H K) : Prop :=
  ∃ χ, L.ConvolutionalWith χ

def EquivariantOn (L : SingleLayer G H K) (χ : G → ℂ) : Prop :=
  ∀ (g : G) (f : G ⧸ H → ℂ),
    IntegrableConvolution L.μ f χ →
    IntegrableConvolution L.μ (inducedAction (G := G) g f) χ →
    pointwise L.σ (L.φ (inducedAction (G := G) g f)) =
      inducedAction (G := G) g (pointwise L.σ (L.φ f))

theorem forwardStatement (L : SingleLayer G H K) :
    Measure.IsHaarMeasure L.μ →
    IsProbabilityMeasure L.μ →
    ∀ χ, L.ConvolutionalWith χ → L.EquivariantOn χ := by
  intro _hHaar _hProb χ hConv
  rcases hConv with ⟨_hBi, hConvEq⟩
  intro g f hfInt hfInt'
  funext x
  refine QuotientGroup.induction_on x ?_
  intro u
  simp [pointwise, inducedAction, MulAction.Quotient.smul_mk]
  have hleft := hConvEq (inducedAction (G := G) g f) hfInt' u
  have hright := hConvEq f hfInt (g⁻¹ * u)
  rw [hleft, hright]
  rw [convolution_inducedAction L.μ f χ g u]

noncomputable def ofFilter (μ : Measure G) [MeasurableMul G] [Measure.IsMulRightInvariant μ]
    (H K : Subgroup G) (χ : G → ℂ) (hχ : ∀ (g : G) (k : K), χ (g * (k : G)) = χ g) (σ : ℂ → ℂ) :
    SingleLayer G H K where
  μ := μ
  φ := fun f => quotientConvLayer μ f χ hχ
  σ := σ

theorem ofFilter_convolutionalWith (μ : Measure G) [MeasurableMul G]
    [Measure.IsMulRightInvariant μ] (H K : Subgroup G) (χ : G → ℂ) (hBi : BiInvariant H K χ)
    (σ : ℂ → ℂ) : (ofFilter μ H K χ hBi.2 σ).ConvolutionalWith χ := by
  refine ⟨hBi, ?_⟩
  intro f _hfInt u
  simp [ofFilter, quotientConvLayer_mk μ f χ hBi.2 u]

end SingleLayer

end CompactGroupCNN.Compact
