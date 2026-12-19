module

public import CompactGroupCNN.Finite.Multilayer
public import CompactGroupCNN.Finite.InjectiveConverse

@[expose] public section

namespace CompactGroupCNN.Finite.Network

open CompactGroupCNN

variable {G : Type*} [Group G] {L : ℕ}

def LayerwiseLinear (N : Network G ℂ L) : Prop :=
  ∀ ℓ : Fin L, IsLinearMap ℂ (N.φ ℓ)

def LayerwiseInjective (N : Network G ℂ L) : Prop :=
  ∀ ℓ : Fin L, Function.Injective (N.σ ℓ)

def FullLayerEquivariant (N : Network G ℂ L) : Prop :=
  ∀ ℓ : Fin L,
    Equivariant (G := G) (X := G ⧸ N.H ℓ.castSucc) (Y := G ⧸ N.H ℓ.succ)
      (R := ℂ) (S := ℂ) (fun f => pointwise (N.σ ℓ) (N.φ ℓ f))

theorem isConvolutional_of_fullLayerEquivariant [Fintype G]
    (N : Network G ℂ L) (hLinear : N.LayerwiseLinear)
    (hInjective : N.LayerwiseInjective) (hEquivariant : N.FullLayerEquivariant) :
    N.IsConvolutional := by
  classical
  have h : ∀ ℓ : Fin L,
      ∃ χ : DoubleCoset (N.H ℓ.castSucc) (N.H ℓ.succ) → ℂ, ∀ f u,
        N.φ ℓ f (QuotientGroup.mk u) =
          quotientConvolution (N.H ℓ.castSucc) (N.H ℓ.succ) f χ u := by
    intro ℓ
    let phi : (G ⧸ N.H ℓ.castSucc → ℂ) →ₗ[ℂ] (G ⧸ N.H ℓ.succ → ℂ) :=
      IsLinearMap.mk' (N.φ ℓ) (hLinear ℓ)
    exact finite_singleLayer_injectiveActivation_converse
      (N.H ℓ.castSucc) (N.H ℓ.succ) phi (N.σ ℓ) (hInjective ℓ) (hEquivariant ℓ)
  refine ⟨fun ℓ => (h ℓ).choose, ?_⟩
  intro ℓ f u
  exact (h ℓ).choose_spec f u

end CompactGroupCNN.Finite.Network
