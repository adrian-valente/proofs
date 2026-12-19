module

public import CompactGroupCNN.Finite.ReachabilityConverse

@[expose] public section

namespace CompactGroupCNN.Finite.Network

open CompactGroupCNN

variable {G : Type*} [Group G] {L : ℕ}

theorem isConvolutional_of_fullLayerSurjective [Fintype G]
    (N : Network G ℂ L) (hLinear : N.LayerwiseLinear)
    (hInjective : N.LayerwiseInjective)
    (hSurjective : N.toGeneric.FullLayerSurjective)
    (hActivation : N.toGeneric.ActivationEquivariant) :
    N.IsConvolutional := by
  refine N.isConvolutional_of_reachable hLinear hInjective ?_ hActivation
  intro ℓ
  exact CompactGroupCNN.Network.reachable_of_fullLayerSurjective
    N.toGeneric hSurjective ℓ.castSucc

end CompactGroupCNN.Finite.Network
