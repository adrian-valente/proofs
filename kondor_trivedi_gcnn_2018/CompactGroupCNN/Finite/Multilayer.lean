module

public import CompactGroupCNN.Network.Generic
public import CompactGroupCNN.Finite.QuotientConvolution

@[expose] public section

namespace CompactGroupCNN.Finite

variable {G R : Type*} [Group G]

structure Network (G R : Type*) [Group G] (L : ℕ) where
  H : Fin (L + 1) → Subgroup G
  φ : ∀ ℓ : Fin L, (G ⧸ H ℓ.castSucc → R) → (G ⧸ H ℓ.succ → R)
  σ : ∀ _ : Fin L, R → R

namespace Network

variable {G R : Type*} [Group G] {L : ℕ}

def toGeneric (N : Network G R L) : CompactGroupCNN.Network G L where
  X ℓ := G ⧸ N.H ℓ
  V _ := R
  action _ := inferInstance
  φ := N.φ
  σ := N.σ

def IsConvolutional [Fintype G] [CommSemiring R] (N : Network G R L) : Prop :=
  ∃ χ : ∀ ℓ : Fin L, DoubleCoset (N.H ℓ.castSucc) (N.H ℓ.succ) → R,
    ∀ ℓ f u,
      N.φ ℓ f (QuotientGroup.mk u) =
        quotientConvolution (N.H ℓ.castSucc) (N.H ℓ.succ) f (χ ℓ) u

def ofFilters [Fintype G] [CommSemiring R]
    (H : Fin (L + 1) → Subgroup G)
    (χ : ∀ ℓ : Fin L, DoubleCoset (H ℓ.castSucc) (H ℓ.succ) → R)
    (σ : ∀ _ : Fin L, R → R) : Network G R L where
  H := H
  φ ℓ := quotientConvLayer (H ℓ.castSucc) (H ℓ.succ) (χ ℓ)
  σ := σ

theorem ofFilters_isConvolutional [Fintype G] [CommSemiring R]
    (H : Fin (L + 1) → Subgroup G)
    (χ : ∀ ℓ : Fin L, DoubleCoset (H ℓ.castSucc) (H ℓ.succ) → R)
    (σ : ∀ _ : Fin L, R → R) :
    (ofFilters H χ σ).IsConvolutional := by
  refine ⟨χ, ?_⟩
  intro ℓ f u
  exact quotientConvLayer_mk (H ℓ.castSucc) (H ℓ.succ) (χ ℓ) f u

theorem forwardStatement [Fintype G] [CommSemiring R] (N : Network G R L) :
    N.IsConvolutional → N.toGeneric.ActivationEquivariant := by
  rintro ⟨χ, hχ⟩
  apply CompactGroupCNN.Network.forwardStatement N.toGeneric
  intro ℓ
  change Equivariant (G := G) (N.φ ℓ)
  have hφ : N.φ ℓ = quotientConvLayer (N.H ℓ.castSucc) (N.H ℓ.succ) (χ ℓ) := by
    funext f x
    refine QuotientGroup.induction_on x ?_
    intro u
    rw [hχ ℓ f u, quotientConvLayer_mk]
  rw [hφ]
  exact quotientConvLayer_equivariant (N.H ℓ.castSucc) (N.H ℓ.succ) (χ ℓ)

theorem ofFilters_forward [Fintype G] [CommSemiring R]
    (H : Fin (L + 1) → Subgroup G)
    (χ : ∀ ℓ : Fin L, DoubleCoset (H ℓ.castSucc) (H ℓ.succ) → R)
    (σ : ∀ _ : Fin L, R → R) :
    (ofFilters H χ σ).toGeneric.ActivationEquivariant := by
  exact forwardStatement (ofFilters H χ σ) (ofFilters_isConvolutional H χ σ)

end Network

end CompactGroupCNN.Finite
