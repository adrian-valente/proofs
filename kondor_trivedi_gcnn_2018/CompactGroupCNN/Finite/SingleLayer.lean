module

public import CompactGroupCNN.Network.Generic
public import CompactGroupCNN.Finite.QuotientConvolution

@[expose] public section

namespace CompactGroupCNN.Finite

variable {G R : Type*} [Group G]

structure SingleLayer (G R : Type*) [Group G] (H K : Subgroup G) where
  φ : (G ⧸ H → R) → (G ⧸ K → R)
  σ : R → R

namespace SingleLayer

variable {G R : Type*} [Group G] {H K : Subgroup G}

def toGeneric (L : SingleLayer G R H K) : Layer G (G ⧸ H) (G ⧸ K) R R where
  φ := L.φ
  σ := L.σ

def IsConvolutional [Fintype G] [CommSemiring R] (L : SingleLayer G R H K) : Prop :=
  ∃ χ : DoubleCoset H K → R, ∀ f u,
    L.φ f (QuotientGroup.mk u) = quotientConvolution H K f χ u

def forwardStatement [Fintype G] [CommSemiring R] (L : SingleLayer G R H K) : Prop :=
  L.IsConvolutional →
    Equivariant (G := G) (fun f => pointwise L.σ (L.φ f))

def ofFilter [Fintype G] [CommSemiring R]
    (H K : Subgroup G) (χ : DoubleCoset H K → R) (σ : R → R) : SingleLayer G R H K where
  φ := quotientConvLayer H K χ
  σ := σ

theorem ofFilter_isConvolutional [Fintype G] [CommSemiring R]
    (H K : Subgroup G) (χ : DoubleCoset H K → R) (σ : R → R) :
    (ofFilter H K χ σ).IsConvolutional := by
  refine ⟨χ, ?_⟩
  intro f u
  exact quotientConvLayer_mk H K χ f u

theorem ofFilter_forward [Fintype G] [CommSemiring R]
    (H K : Subgroup G) (χ : DoubleCoset H K → R) (σ : R → R) :
    Equivariant (G := G) (fun f => pointwise σ ((ofFilter H K χ σ).φ f)) := by
  exact quotientConvLayer_pointwise_equivariant H K χ σ

theorem ofFilter_forwardStatement [Fintype G] [CommSemiring R]
    (H K : Subgroup G) (χ : DoubleCoset H K → R) (σ : R → R) :
    (ofFilter H K χ σ).forwardStatement := by
  unfold forwardStatement
  intro _
  exact ofFilter_forward H K χ σ

end SingleLayer

end CompactGroupCNN.Finite
