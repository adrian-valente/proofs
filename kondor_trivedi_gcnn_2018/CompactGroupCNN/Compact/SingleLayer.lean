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

def forwardStatement (L : SingleLayer G H K) : Prop :=
  Measure.IsHaarMeasure L.μ →
  IsProbabilityMeasure L.μ →
  ∀ χ, L.ConvolutionalWith χ → L.EquivariantOn χ

end SingleLayer

end CompactGroupCNN.Compact
