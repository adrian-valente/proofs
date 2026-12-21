module

public import Mathlib
public import Mathlib.GroupTheory.GroupAction.Quotient
public import CompactGroupCNN.Core.Basic

@[expose] public section

namespace CompactGroupCNN.Homogeneous

open MulAction

variable {G X Y R S : Type*}

section OrbitStabilizer

variable [Group G] [MulAction G X]

theorem ofQuotientStabilizer_surjective (x₀ : X) [IsPretransitive G X] :
    Function.Surjective (ofQuotientStabilizer G x₀) := by
  intro y
  obtain ⟨g, hg⟩ := exists_smul_eq G x₀ y
  exact ⟨QuotientGroup.mk g, by rw [ofQuotientStabilizer_mk, hg]⟩

theorem isPretransitive_quotientStabilizer (x₀ : X) :
    IsPretransitive G (G ⧸ stabilizer G x₀) :=
  inferInstance

noncomputable def quotientStabilizerEquiv (x₀ : X) [IsPretransitive G X] :
    G ⧸ stabilizer G x₀ ≃ X :=
  Equiv.ofBijective (ofQuotientStabilizer G x₀)
    ⟨injective_ofQuotientStabilizer G x₀, ofQuotientStabilizer_surjective x₀⟩

@[simp] theorem quotientStabilizerEquiv_mk (x₀ : X) [IsPretransitive G X] (g : G) :
    quotientStabilizerEquiv x₀ (QuotientGroup.mk g) = g • x₀ :=
  ofQuotientStabilizer_mk G x₀ g

theorem quotientStabilizerEquiv_smul (x₀ : X) [IsPretransitive G X] (g : G)
    (q : G ⧸ stabilizer G x₀) :
    quotientStabilizerEquiv x₀ (g • q) = g • quotientStabilizerEquiv x₀ q :=
  ofQuotientStabilizer_smul G x₀ g q

theorem quotientStabilizerEquiv_symm_smul (x₀ : X) [IsPretransitive G X] (g : G) (y : X) :
    (quotientStabilizerEquiv (G := G) x₀).symm (g • y) =
      g • (quotientStabilizerEquiv (G := G) x₀).symm y := by
  apply (quotientStabilizerEquiv (G := G) x₀).injective
  simp [quotientStabilizerEquiv_smul]

@[simp] theorem quotientStabilizerEquiv_symm_mk (x₀ : X) [IsPretransitive G X] (g : G) :
    (quotientStabilizerEquiv (G := G) x₀).symm (g • x₀) = QuotientGroup.mk g := by
  apply (quotientStabilizerEquiv (G := G) x₀).injective
  simp

theorem quotientStabilizerEquiv_symm_eq_mk (x₀ : X) [IsPretransitive G X] {y : X} {g : G}
    (hg : g • x₀ = y) : (quotientStabilizerEquiv (G := G) x₀).symm y = QuotientGroup.mk g := by
  rw [← hg, quotientStabilizerEquiv_symm_mk]

noncomputable def quotientStabilizerHom (x₀ : X) [IsPretransitive G X] :
    G ⧸ stabilizer G x₀ →[G] X where
  toFun := quotientStabilizerEquiv x₀
  map_smul' := quotientStabilizerEquiv_smul x₀

noncomputable def quotientStabilizerArrowEquiv (x₀ : X) [IsPretransitive G X] :
    (X → R) ≃ (G ⧸ stabilizer G x₀ → R) :=
  Equiv.arrowCongr (quotientStabilizerEquiv x₀).symm (Equiv.refl R)

@[simp] theorem quotientStabilizerArrowEquiv_apply (x₀ : X) [IsPretransitive G X]
    (f : X → R) (q : G ⧸ stabilizer G x₀) :
    quotientStabilizerArrowEquiv x₀ f q = f (quotientStabilizerEquiv x₀ q) :=
  rfl

@[simp] theorem quotientStabilizerArrowEquiv_symm_apply (x₀ : X) [IsPretransitive G X]
    (f : G ⧸ stabilizer G x₀ → R) (y : X) :
    (quotientStabilizerArrowEquiv x₀).symm f y = f ((quotientStabilizerEquiv x₀).symm y) :=
  rfl

theorem quotientStabilizerArrowEquiv_inducedAction (x₀ : X) [IsPretransitive G X]
    (g : G) (f : X → R) :
    quotientStabilizerArrowEquiv (G := G) x₀ (inducedAction g f) =
      inducedAction g (quotientStabilizerArrowEquiv (G := G) x₀ f) := by
  funext q
  simp [inducedAction, quotientStabilizerEquiv_smul]

theorem quotientStabilizerArrowEquiv_symm_inducedAction (x₀ : X) [IsPretransitive G X]
    (g : G) (f : G ⧸ stabilizer G x₀ → R) :
    (quotientStabilizerArrowEquiv (G := G) x₀).symm (inducedAction g f) =
      inducedAction g ((quotientStabilizerArrowEquiv (G := G) x₀).symm f) := by
  funext y
  simp [inducedAction, quotientStabilizerEquiv_symm_smul]

theorem equivariant_quotientStabilizerArrowCongr_twoSpace (x₀ : X) (y₀ : Y)
    [MulAction G Y] [IsPretransitive G X] [IsPretransitive G Y]
    {φ : (X → R) → (Y → S)} (hφ : Equivariant (G := G) φ) :
    Equivariant (G := G) (X := G ⧸ stabilizer G x₀) (Y := G ⧸ stabilizer G y₀)
      (fun f => quotientStabilizerArrowEquiv (G := G) (R := S) y₀
        (φ ((quotientStabilizerArrowEquiv (G := G) (R := R) x₀).symm f))) := by
  unfold Equivariant at hφ ⊢
  intro g f
  simp only [quotientStabilizerArrowEquiv_symm_inducedAction, hφ g,
    quotientStabilizerArrowEquiv_inducedAction]

theorem equivariant_quotientStabilizerArrowCongr (x₀ : X) [IsPretransitive G X]
    {φ : (X → R) → (X → S)} (hφ : Equivariant (G := G) φ) :
    Equivariant (G := G) (X := G ⧸ stabilizer G x₀) (Y := G ⧸ stabilizer G x₀)
      (fun f => quotientStabilizerArrowEquiv (G := G) (R := S) x₀
        (φ ((quotientStabilizerArrowEquiv (G := G) (R := R) x₀).symm f))) :=
  equivariant_quotientStabilizerArrowCongr_twoSpace (Y := X) x₀ x₀ hφ

end OrbitStabilizer

end CompactGroupCNN.Homogeneous
