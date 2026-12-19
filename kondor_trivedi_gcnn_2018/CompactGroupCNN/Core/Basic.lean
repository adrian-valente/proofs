module

public import Mathlib

@[expose] public section

namespace CompactGroupCNN

variable {G X Y Z R R₁ R₂ R₃ S : Type*}

def inducedAction [Group G] [MulAction G X] (g : G) (f : X → R) : X → R :=
  fun x => f (g⁻¹ • x)

def Equivariant [Group G] [MulAction G X] [MulAction G Y]
    (φ : (X → R) → (Y → S)) : Prop :=
  ∀ (g : G) (f : X → R), φ (inducedAction g f) = inducedAction g (φ f)

def pointwise (σ : R → S) (f : X → R) : X → S :=
  fun x => σ (f x)

theorem inducedAction_one [Group G] [MulAction G X] (f : X → R) :
    inducedAction (1 : G) f = f := by
  funext x
  simp [inducedAction]

theorem inducedAction_mul [Group G] [MulAction G X] (g h : G) (f : X → R) :
    inducedAction (g * h) f = inducedAction g (inducedAction h f) := by
  funext x
  simp [inducedAction, mul_inv_rev, mul_smul]

theorem pointwise_equivariant [Group G] [MulAction G X]
    (σ : R → S) : Equivariant (G := G) (X := X) (Y := X) (pointwise σ) := by
  unfold Equivariant
  intro g f
  funext x
  rfl

theorem Equivariant.comp [Group G] [MulAction G X] [MulAction G Y] [MulAction G Z]
    {φ : (Y → R₂) → (Z → R₃)} {ψ : (X → R₁) → (Y → R₂)}
    (hφ : Equivariant (G := G) φ) (hψ : Equivariant (G := G) ψ) :
    Equivariant (G := G) (φ ∘ ψ) := by
  unfold Equivariant at *
  intro g f
  simp only [Function.comp_apply, hφ, hψ]

theorem equivariant_of_pointwise_comp_injective [Group G] [MulAction G X] [MulAction G Y]
    {φ : (X → R) → (Y → S)} {σ : S → S} (hσ : Function.Injective σ)
    (h : Equivariant (G := G) (fun f => pointwise σ (φ f))) :
    Equivariant (G := G) φ := by
  intro g f
  funext y
  apply hσ
  exact congrFun (h g f) y

end CompactGroupCNN
