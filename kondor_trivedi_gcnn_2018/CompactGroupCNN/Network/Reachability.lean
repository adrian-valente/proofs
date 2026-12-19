module

public import CompactGroupCNN.Network.Generic

@[expose] public section

namespace CompactGroupCNN

namespace Network

variable {G : Type*} [Group G] {L : ℕ}

def activations (N : Network G L) (input : N.X 0 → N.V 0) :
    ∀ ℓ, N.X ℓ → N.V ℓ :=
  Fin.induction (motive := fun ℓ => N.X ℓ → N.V ℓ) input
    (fun ℓ ih => pointwise (N.σ ℓ) (N.φ ℓ ih))

@[simp] theorem activations_zero (N : Network G L) (input : N.X 0 → N.V 0) :
    N.activations input 0 = input := by
  rfl

@[simp] theorem activations_succ (N : Network G L) (input : N.X 0 → N.V 0)
    (ℓ : Fin L) :
    N.activations input ℓ.succ =
      pointwise (N.σ ℓ) (N.φ ℓ (N.activations input ℓ.castSucc)) := by
  rfl

theorem isActivation_activations (N : Network G L) (input : N.X 0 → N.V 0) :
    N.IsActivation input (N.activations input) := by
  constructor
  · exact N.activations_zero input
  · intro ℓ
    exact N.activations_succ input ℓ

def FullLayerSurjective (N : Network G L) : Prop :=
  ∀ ℓ : Fin L, Function.Surjective (fun f => pointwise (N.σ ℓ) (N.φ ℓ f))

def FullLayerEquivariant (N : Network G L) : Prop :=
  ∀ ℓ : Fin L,
    @Equivariant G (N.X ℓ.castSucc) (N.X ℓ.succ)
      (N.V ℓ.castSucc) (N.V ℓ.succ) _
      (N.action ℓ.castSucc) (N.action ℓ.succ)
      (fun f => pointwise (N.σ ℓ) (N.φ ℓ f))

def Reachable (N : Network G L) (ℓ : Fin (L + 1)) : Prop :=
  ∀ f : N.X ℓ → N.V ℓ, ∃ input : N.X 0 → N.V 0, N.activations input ℓ = f

theorem exists_input_activations_eq (N : Network G L)
    (hSurjective : N.FullLayerSurjective) (ℓ : Fin (L + 1))
    (f : N.X ℓ → N.V ℓ) :
    ∃ input : N.X 0 → N.V 0, N.activations input ℓ = f := by
  induction ℓ using Fin.induction with
  | zero => exact ⟨f, N.activations_zero f⟩
  | succ ℓ ih =>
      rcases hSurjective ℓ f with ⟨g, hg⟩
      rcases ih g with ⟨input, hinput⟩
      refine ⟨input, ?_⟩
      rw [N.activations_succ, hinput]
      exact hg

theorem reachable_of_fullLayerSurjective (N : Network G L)
    (hSurjective : N.FullLayerSurjective) (ℓ : Fin (L + 1)) : Reachable N ℓ := by
  intro f
  exact N.exists_input_activations_eq hSurjective ℓ f

theorem fullLayerEquivariant_of_reachable (N : Network G L)
    (hReachable : ∀ ℓ : Fin L, Reachable N ℓ.castSucc)
    (hActivation : N.ActivationEquivariant) : N.FullLayerEquivariant := by
  intro ℓ g f
  rcases hReachable ℓ f with ⟨input, hinput⟩
  have h := hActivation g input (N.activations input)
    (N.activations (@inducedAction G (N.X 0) (N.V 0) _ (N.action 0) g input))
    (N.isActivation_activations input)
    (N.isActivation_activations
      (@inducedAction G (N.X 0) (N.V 0) _ (N.action 0) g input))
  change pointwise (N.σ ℓ)
      (N.φ ℓ (@inducedAction G (N.X ℓ.castSucc) (N.V ℓ.castSucc) _
        (N.action ℓ.castSucc) g f)) =
    @inducedAction G (N.X ℓ.succ) (N.V ℓ.succ) _ (N.action ℓ.succ) g
      (pointwise (N.σ ℓ) (N.φ ℓ f))
  rw [← hinput, ← h ℓ.castSucc, ← N.activations_succ, h ℓ.succ,
    N.activations_succ, hinput]

theorem fullLayerEquivariant_of_activationEquivariant (N : Network G L)
    (hSurjective : N.FullLayerSurjective) (hActivation : N.ActivationEquivariant) :
    N.FullLayerEquivariant := by
  apply N.fullLayerEquivariant_of_reachable _ hActivation
  intro ℓ
  exact N.reachable_of_fullLayerSurjective hSurjective ℓ.castSucc

end Network

end CompactGroupCNN
