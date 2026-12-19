module

public import CompactGroupCNN.Network.Reachability
public import CompactGroupCNN.Finite.MultilayerConverse

@[expose] public section

namespace CompactGroupCNN.Finite.Network

open CompactGroupCNN

variable {G : Type*} [Group G] {L : ℕ}

theorem isConvolutional_of_reachable [Fintype G]
    (N : Network G ℂ L) (hLinear : N.LayerwiseLinear)
    (hInjective : N.LayerwiseInjective)
    (hReachable : ∀ ℓ : Fin L, CompactGroupCNN.Network.Reachable N.toGeneric ℓ.castSucc)
    (hActivation : N.toGeneric.ActivationEquivariant) : N.IsConvolutional := by
  apply N.isConvolutional_of_fullLayerEquivariant hLinear hInjective
  exact CompactGroupCNN.Network.fullLayerEquivariant_of_reachable
    N.toGeneric hReachable hActivation

end CompactGroupCNN.Finite.Network
