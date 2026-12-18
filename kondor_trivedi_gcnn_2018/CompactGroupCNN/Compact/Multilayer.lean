module

public import CompactGroupCNN.Network.Generic
public import CompactGroupCNN.Compact.Convolution

@[expose] public section

namespace CompactGroupCNN.Compact

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

structure Network (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (L : ℕ) where
  H : Fin (L + 1) → Subgroup G
  μ : Measure G
  φ : ∀ ℓ : Fin L, (G ⧸ H ℓ.castSucc → ℂ) → (G ⧸ H ℓ.succ → ℂ)
  σ : ∀ _ : Fin L, ℂ → ℂ

namespace Network

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {L : ℕ}

def toGeneric (N : Network G L) : CompactGroupCNN.Network G L where
  X ℓ := G ⧸ N.H ℓ
  V _ := ℂ
  action _ := inferInstance
  φ := N.φ
  σ := N.σ

def ConvolutionalWith (N : Network G L) (χ : ∀ _ : Fin L, G → ℂ) : Prop :=
  (∀ ℓ, BiInvariant (N.H ℓ.castSucc) (N.H ℓ.succ) (χ ℓ)) ∧
    ∀ ℓ (f : G ⧸ N.H ℓ.castSucc → ℂ), IntegrableConvolution N.μ f (χ ℓ) →
      ∀ u : G, N.φ ℓ f (QuotientGroup.mk u) = convolution N.μ f (χ ℓ) u

def IsConvolutional (N : Network G L) : Prop :=
  ∃ χ, N.ConvolutionalWith χ

def IntegrableActivations (N : Network G L) (χ : ∀ _ : Fin L, G → ℂ)
    (f : ∀ ℓ, G ⧸ N.H ℓ → ℂ) : Prop :=
  ∀ ℓ : Fin L, IntegrableConvolution N.μ (f ℓ.castSucc) (χ ℓ)

def ActivationEquivariantOn (N : Network G L) (χ : ∀ _ : Fin L, G → ℂ) : Prop :=
  ∀ (g : G) (input : G ⧸ N.H 0 → ℂ) (f f' : ∀ ℓ, G ⧸ N.H ℓ → ℂ),
    N.toGeneric.IsActivation input f →
    N.toGeneric.IsActivation
      (@inducedAction G (G ⧸ N.H 0) ℂ _ (inferInstance) g input) f' →
    N.IntegrableActivations χ f →
    N.IntegrableActivations χ f' →
    ∀ ℓ, f' ℓ = @inducedAction G (G ⧸ N.H ℓ) ℂ _ (inferInstance) g (f ℓ)

def forwardStatement (N : Network G L) : Prop :=
  Measure.IsHaarMeasure N.μ →
  IsProbabilityMeasure N.μ →
  ∀ χ, N.ConvolutionalWith χ → N.ActivationEquivariantOn χ

end Network

end CompactGroupCNN.Compact
