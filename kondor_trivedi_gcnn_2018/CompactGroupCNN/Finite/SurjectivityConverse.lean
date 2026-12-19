module

public import CompactGroupCNN.Network.Reachability
public import CompactGroupCNN.Finite.MultilayerConverse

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
  apply N.isConvolutional_of_fullLayerEquivariant hLinear hInjective
  exact CompactGroupCNN.Network.fullLayerEquivariant_of_activationEquivariant
    N.toGeneric hSurjective hActivation

end CompactGroupCNN.Finite.Network
