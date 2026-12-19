module

public import Mathlib
public import CompactGroupCNN.Core.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

namespace CompactGroupCNN

variable {G R : Type*}

def doubleCosetRel [Group G] (H K : Subgroup G) : Setoid G where
  r a b := ∃ h : H, ∃ k : K, b = (h : G) * a * (k : G)
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact ⟨1, 1, by simp⟩
    · intro a b hab
      rcases hab with ⟨h, k, rfl⟩
      refine ⟨h⁻¹, k⁻¹, ?_⟩
      simp [mul_assoc]
    · intro a b c hab hbc
      rcases hab with ⟨h, k, rfl⟩
      rcases hbc with ⟨h', k', rfl⟩
      refine ⟨h' * h, k * k', ?_⟩
      simp [mul_assoc]

abbrev DoubleCoset [Group G] (H K : Subgroup G) := Quotient (doubleCosetRel H K)
abbrev RightCoset [Group G] (H : Subgroup G) := Quotient (QuotientGroup.rightRel H)

def leftCosetLift [Group G] {H : Subgroup G} (f : G ⧸ H → R) (g : G) : R :=
  f (QuotientGroup.mk g)

def rightCosetLift [Group G] {H : Subgroup G} (f : RightCoset H → R) (g : G) : R :=
  f (Quotient.mk'' g)

def doubleCosetLift [Group G] {H K : Subgroup G} (f : DoubleCoset H K → R) (g : G) : R :=
  f (Quotient.mk'' g)

theorem leftCosetLift_mul_right [Group G] {H : Subgroup G}
    (f : G ⧸ H → R) (g : G) (h : H) :
    leftCosetLift f (g * (h : G)) = leftCosetLift f g := by
  unfold leftCosetLift
  rw [QuotientGroup.mk_mul_of_mem g h.property]

theorem rightCosetLift_mul_left [Group G] {H : Subgroup G}
    (f : RightCoset H → R) (h : H) (g : G) :
    rightCosetLift f ((h : G) * g) = rightCosetLift f g := by
  unfold rightCosetLift
  apply congrArg f
  apply Quotient.sound'
  rw [QuotientGroup.rightRel_apply]
  simp [mul_inv_rev]

theorem doubleCosetLift_mul_left [Group G] {H K : Subgroup G}
    (f : DoubleCoset H K → R) (h : H) (g : G) :
    doubleCosetLift f ((h : G) * g) = doubleCosetLift f g := by
  unfold doubleCosetLift
  apply congrArg f
  apply Quotient.sound'
  change ∃ h' : H, ∃ k' : K, g = (h' : G) * ((h : G) * g) * (k' : G)
  refine ⟨h⁻¹, 1, ?_⟩
  simp

theorem doubleCosetLift_mul_right [Group G] {H K : Subgroup G}
    (f : DoubleCoset H K → R) (g : G) (k : K) :
    doubleCosetLift f (g * (k : G)) = doubleCosetLift f g := by
  unfold doubleCosetLift
  apply congrArg f
  apply Quotient.sound'
  change ∃ h' : H, ∃ k' : K, g = (h' : G) * (g * (k : G)) * (k' : G)
  refine ⟨1, k⁻¹, ?_⟩
  simp [mul_assoc]

def descendLeftCoset [Group G] {K : Subgroup G} (F : G → R)
    (hF : ∀ (g : G) (k : K), F (g * (k : G)) = F g) : G ⧸ K → R :=
  fun q => Quotient.liftOn' q F (by
    intro a b hab
    have hmem : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.mp hab
    let k : K := ⟨a⁻¹ * b, hmem⟩
    have h := hF a k
    dsimp [k] at h
    simpa [mul_assoc] using h.symm)

theorem descendLeftCoset_mk [Group G] {K : Subgroup G} (F : G → R)
    (hF : ∀ (g : G) (k : K), F (g * (k : G)) = F g) (g : G) :
    descendLeftCoset F hF (QuotientGroup.mk g) = F g := rfl

def quotientConvolution [Group G] [Fintype G] [CommSemiring R]
    (H K : Subgroup G) (f : G ⧸ H → R) (χ : DoubleCoset H K → R) (u : G) : R :=
  ∑ v : G, leftCosetLift f (u * v⁻¹) * doubleCosetLift χ v

theorem quotientConvolution_mul_right [Group G] [Fintype G] [CommSemiring R]
    (H K : Subgroup G) (f : G ⧸ H → R) (χ : DoubleCoset H K → R)
    (u : G) (k : K) :
    quotientConvolution H K f χ (u * (k : G)) = quotientConvolution H K f χ u := by
  let e : G ≃ G := Equiv.mulRight (k : G)
  let F : G → R := fun v =>
    leftCosetLift f (u * (k : G) * v⁻¹) * doubleCosetLift χ v
  calc
    quotientConvolution H K f χ (u * (k : G)) = ∑ v : G, F v := rfl
    _ = ∑ v : G, F (e v) := (e.sum_comp F).symm
    _ = ∑ v : G, leftCosetLift f (u * v⁻¹) * doubleCosetLift χ v := by
      apply Finset.sum_congr rfl
      intro v _
      dsimp [F, e]
      rw [show u * (k : G) * (v * (k : G))⁻¹ = u * v⁻¹ by simp [mul_assoc]]
      rw [doubleCosetLift_mul_right]
    _ = quotientConvolution H K f χ u := rfl

def quotientConvLayer [Group G] [Fintype G] [CommSemiring R]
    (H K : Subgroup G) (χ : DoubleCoset H K → R) (f : G ⧸ H → R) : G ⧸ K → R :=
  descendLeftCoset (quotientConvolution H K f χ) (quotientConvolution_mul_right H K f χ)

theorem quotientConvLayer_mk [Group G] [Fintype G] [CommSemiring R]
    (H K : Subgroup G) (χ : DoubleCoset H K → R) (f : G ⧸ H → R) (u : G) :
    quotientConvLayer H K χ f (QuotientGroup.mk u) = quotientConvolution H K f χ u := rfl

def quotientConvLinearMap [Group G] [Fintype G] [CommSemiring R]
    (H K : Subgroup G) (χ : DoubleCoset H K → R) :
    (G ⧸ H → R) →ₗ[R] (G ⧸ K → R) where
  toFun := quotientConvLayer H K χ
  map_add' f₁ f₂ := by
    funext x
    refine QuotientGroup.induction_on x ?_
    intro u
    simp [quotientConvLayer_mk, quotientConvolution, leftCosetLift, add_mul,
      Finset.sum_add_distrib]
  map_smul' c f := by
    funext x
    refine QuotientGroup.induction_on x ?_
    intro u
    simp [quotientConvLayer_mk, quotientConvolution, leftCosetLift, smul_eq_mul,
      Finset.mul_sum, mul_assoc]

theorem quotientConvLayer_equivariant [Group G] [Fintype G] [CommSemiring R]
    (H K : Subgroup G) (χ : DoubleCoset H K → R) :
    Equivariant (G := G) (X := G ⧸ H) (Y := G ⧸ K) (R := R) (S := R)
      (fun f => quotientConvLayer H K χ f) := by
  unfold Equivariant
  intro g f
  funext x
  refine QuotientGroup.induction_on x ?_
  intro u
  simp [quotientConvLayer_mk, inducedAction, quotientConvolution, leftCosetLift,
    MulAction.Quotient.smul_mk, mul_assoc]

theorem quotientConvLayer_pointwise_equivariant [Group G] [Fintype G] [CommSemiring R]
    (H K : Subgroup G) (χ : DoubleCoset H K → R) (σ : R → R) :
    Equivariant (G := G) (X := G ⧸ H) (Y := G ⧸ K) (R := R) (S := R)
      (fun f => pointwise σ (quotientConvLayer H K χ f)) := by
  exact Equivariant.comp (pointwise_equivariant (G := G) (X := G ⧸ K) σ)
    (quotientConvLayer_equivariant H K χ)

end CompactGroupCNN
