module

public import CompactGroupCNN.Finite.Converse

@[expose] public section

namespace CompactGroupCNN.Finite

open CompactGroupCNN

variable {G : Type*} [Group G]

theorem finite_singleLayer_injectiveActivation_converse [Fintype G]
    (H K : Subgroup G) (phi : (G ⧸ H → ℂ) →ₗ[ℂ] (G ⧸ K → ℂ))
    (σ : ℂ → ℂ) (hσ : Function.Injective σ) :
    Equivariant (G := G) (fun f => pointwise σ (phi f)) →
      ∃ χ : DoubleCoset H K → ℂ, ∀ f u,
        phi f (QuotientGroup.mk u) = quotientConvolution H K f χ u := by
  intro h
  apply finite_singleLayer_converse H K phi
  exact equivariant_of_pointwise_comp_injective hσ h

theorem finite_singleLayer_injectiveActivation_converse_layer [Fintype G]
    (H K : Subgroup G) (phi : (G ⧸ H → ℂ) →ₗ[ℂ] (G ⧸ K → ℂ))
    (σ : ℂ → ℂ) (hσ : Function.Injective σ) :
    Equivariant (G := G) (fun f => pointwise σ (phi f)) →
      ∃ χ : DoubleCoset H K → ℂ, ∀ f,
        pointwise σ (phi f) = pointwise σ (quotientConvLayer H K χ f) := by
  intro h
  obtain ⟨χ, hχ⟩ := finite_singleLayer_injectiveActivation_converse H K phi σ hσ h
  refine ⟨χ, ?_⟩
  intro f
  funext x
  refine QuotientGroup.induction_on x ?_
  intro u
  simp only [pointwise]
  rw [hχ f u, quotientConvLayer_mk]

end CompactGroupCNN.Finite
