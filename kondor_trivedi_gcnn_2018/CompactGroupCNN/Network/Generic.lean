module

public import CompactGroupCNN.Core.Basic

@[expose] public section

namespace CompactGroupCNN

universe uX uY uV uW u v

structure Layer (G : Type*) [Group G]
    (X : Type uX) (Y : Type uY) (V : Type uV) (W : Type uW)
    [MulAction G X] [MulAction G Y] where
  φ : (X → V) → (Y → W)
  σ : W → W

namespace Layer

variable {G : Type*} [Group G]
  {X : Type uX} {Y : Type uY} {V : Type uV} {W : Type uW}
  [MulAction G X] [MulAction G Y]

def apply (L : Layer G X Y V W) (f : X → V) : Y → W :=
  pointwise L.σ (L.φ f)

theorem forwardStatement (L : Layer G X Y V W) :
    Equivariant (G := G) L.φ → Equivariant (G := G) L.apply := by
  intro hφ
  unfold Layer.apply
  exact Equivariant.comp (pointwise_equivariant (G := G) (X := Y) L.σ) hφ

end Layer

structure Network (G : Type*) [Group G] (L : ℕ) where
  X : Fin (L + 1) → Type u
  V : Fin (L + 1) → Type v
  action : ∀ ℓ, MulAction G (X ℓ)
  φ : ∀ ℓ : Fin L, (X ℓ.castSucc → V ℓ.castSucc) → (X ℓ.succ → V ℓ.succ)
  σ : ∀ ℓ : Fin L, V ℓ.succ → V ℓ.succ

namespace Network

variable {G : Type*} [Group G] {L : ℕ}

def IsActivation (N : Network G L) (input : N.X 0 → N.V 0)
    (f : ∀ ℓ, N.X ℓ → N.V ℓ) : Prop :=
  f 0 = input ∧
    ∀ ℓ : Fin L, f ℓ.succ = pointwise (N.σ ℓ) (N.φ ℓ (f ℓ.castSucc))

def ActivationEquivariant (N : Network G L) : Prop :=
  ∀ (g : G) (input : N.X 0 → N.V 0) (f f' : ∀ ℓ, N.X ℓ → N.V ℓ),
    N.IsActivation input f →
    N.IsActivation (@inducedAction G (N.X 0) (N.V 0) _ (N.action 0) g input) f' →
    ∀ ℓ, f' ℓ = @inducedAction G (N.X ℓ) (N.V ℓ) _ (N.action ℓ) g (f ℓ)

def LayerEquivariant (N : Network G L) : Prop :=
  ∀ ℓ : Fin L,
    @Equivariant G (N.X ℓ.castSucc) (N.X ℓ.succ)
      (N.V ℓ.castSucc) (N.V ℓ.succ) _
      (N.action ℓ.castSucc) (N.action ℓ.succ) (N.φ ℓ)

theorem forwardStatement (N : Network G L) :
    N.LayerEquivariant → N.ActivationEquivariant := by
  intro hLayer g input f f' hf hf' ℓ
  induction ℓ using Fin.induction with
  | zero => rw [hf'.1, hf.1]
  | succ ℓ ih =>
      rw [hf'.2 ℓ, hf.2 ℓ, ih, hLayer ℓ g (f ℓ.castSucc)]
      rfl

end Network

end CompactGroupCNN
