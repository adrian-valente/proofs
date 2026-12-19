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

theorem forwardStatement (N : Network G L) :
    Measure.IsHaarMeasure N.μ →
    IsProbabilityMeasure N.μ →
    ∀ χ, N.ConvolutionalWith χ → N.ActivationEquivariantOn χ := by
  intro _hHaar _hProb χ hConv
  rcases hConv with ⟨_hBi, hConvEq⟩
  intro g input f f' hAct hAct' hInt hInt'
  rcases hAct with ⟨hf0, hfSucc⟩
  rcases hAct' with ⟨hf'0, hf'Succ⟩
  simp [toGeneric] at hfSucc hf'Succ
  intro ℓ
  refine Fin.induction ?base ?step ℓ
  · rw [hf'0, hf0]
  · intro i ih
    rw [hf'Succ i, hfSucc i]
    rw [ih]
    have hInt1 : IntegrableConvolution N.μ (f i.castSucc) (χ i) := hInt i
    have hInt2 : IntegrableConvolution N.μ (inducedAction (G := G) g (f i.castSucc)) (χ i) := by
      rw [← ih]
      exact hInt' i
    have hLayerEq : N.φ i (inducedAction (G := G) g (f i.castSucc)) =
        inducedAction (G := G) g (N.φ i (f i.castSucc)) := by
      funext x
      refine QuotientGroup.induction_on x ?_
      intro u
      simp [inducedAction, MulAction.Quotient.smul_mk]
      have h1 := hConvEq i (inducedAction (G := G) g (f i.castSucc)) hInt2 u
      have h2 := hConvEq i (f i.castSucc) hInt1 (g⁻¹ * u)
      rw [h1, h2]
      rw [convolution_inducedAction N.μ (f i.castSucc) (χ i) g u]
    rw [hLayerEq]
    exact (pointwise_equivariant (N.σ i)) g (N.φ i (f i.castSucc))

end Network

end CompactGroupCNN.Compact
