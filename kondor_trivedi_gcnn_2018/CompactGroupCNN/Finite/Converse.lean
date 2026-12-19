module

public import CompactGroupCNN.Finite.QuotientConvolution

@[expose] public section

namespace CompactGroupCNN.Finite

open CompactGroupCNN

variable {G : Type*} [Group G]

noncomputable def identityLeftCosetDelta (H : Subgroup G) : G ⧸ H → ℂ := by
  classical
  exact Pi.single (QuotientGroup.mk 1) 1

theorem inducedAction_identityLeftCosetDelta_of_mem {H : Subgroup G} (h : H) :
    inducedAction (h : G) (identityLeftCosetDelta H) = identityLeftCosetDelta H := by
  classical
  funext q
  refine QuotientGroup.induction_on q ?_
  intro u
  have hmem : (h : G)⁻¹ * u ∈ H ↔ u ∈ H := by
    constructor
    · intro hu
      have := H.mul_mem h.property hu
      simpa using this
    · intro hu
      exact H.mul_mem (H.inv_mem h.property) hu
  simp [inducedAction, identityLeftCosetDelta, Pi.single_apply,
    MulAction.Quotient.smul_mk, QuotientGroup.mk_eq_one_iff, hmem]

def descendDoubleCoset {H K : Subgroup G} {R : Type*} (F : G → R)
    (hF : ∀ (g : G) (h : H) (k : K), F ((h : G) * g * (k : G)) = F g) :
    DoubleCoset H K → R :=
  fun q => Quotient.liftOn' q F (by
    intro a b hab
    rcases hab with ⟨h, k, rfl⟩
    exact (hF a h k).symm)

theorem descendDoubleCoset_mk {H K : Subgroup G} {R : Type*} (F : G → R)
    (hF : ∀ (g : G) (h : H) (k : K), F ((h : G) * g * (k : G)) = F g) (g : G) :
    descendDoubleCoset F hF (Quotient.mk'' g) = F g := rfl

noncomputable def converseKernelValue [Fintype G] (H K : Subgroup G)
    (phi : (G ⧸ H → ℂ) →ₗ[ℂ] (G ⧸ K → ℂ)) (u : G) : ℂ :=
  phi (identityLeftCosetDelta H) (QuotientGroup.mk u)

theorem converseKernelValue_mul_right [Fintype G] {H K : Subgroup G}
    (phi : (G ⧸ H → ℂ) →ₗ[ℂ] (G ⧸ K → ℂ)) (u : G) (k : K) :
    converseKernelValue H K phi (u * (k : G)) = converseKernelValue H K phi u := by
  unfold converseKernelValue
  rw [QuotientGroup.mk_mul_of_mem u k.property]

theorem converseKernelValue_mul_left [Fintype G] {H K : Subgroup G}
    (phi : (G ⧸ H → ℂ) →ₗ[ℂ] (G ⧸ K → ℂ))
    (hphi : Equivariant (G := G) phi) (u : G) (h : H) :
    converseKernelValue H K phi ((h : G) * u) = converseKernelValue H K phi u := by
  have hdelta := inducedAction_identityLeftCosetDelta_of_mem (H := H) h
  have heq := congrFun (hphi (h : G) (identityLeftCosetDelta H))
    (QuotientGroup.mk ((h : G) * u))
  rw [hdelta] at heq
  simpa [converseKernelValue, inducedAction, MulAction.Quotient.smul_mk, mul_assoc] using heq

theorem apply_inducedAction_identityLeftCosetDelta [Fintype G] {H K : Subgroup G}
    (phi : (G ⧸ H → ℂ) →ₗ[ℂ] (G ⧸ K → ℂ))
    (hphi : Equivariant (G := G) phi) (v u : G) :
    phi (inducedAction v (identityLeftCosetDelta H)) (QuotientGroup.mk u) =
      converseKernelValue H K phi (v⁻¹ * u) := by
  have heq := congrFun (hphi v (identityLeftCosetDelta H)) (QuotientGroup.mk u)
  simpa [converseKernelValue, inducedAction, MulAction.Quotient.smul_mk] using heq

theorem sum_mul_inducedAction_identityLeftCosetDelta [Fintype G] {H : Subgroup G}
    (f : G ⧸ H → ℂ) (u : G) :
    (∑ v : G, f (QuotientGroup.mk v) *
      inducedAction v (identityLeftCosetDelta H) (QuotientGroup.mk u)) =
        (Nat.card H : ℂ) * f (QuotientGroup.mk u) := by
  classical
  let p : G → Prop := fun v => v⁻¹ * u ∈ H
  have hterm (v : G) : f (QuotientGroup.mk v) *
      inducedAction v (identityLeftCosetDelta H) (QuotientGroup.mk u) =
      if p v then f (QuotientGroup.mk u) else 0 := by
    by_cases hv : p v
    · have hvv : QuotientGroup.mk v = QuotientGroup.mk u := QuotientGroup.eq.mpr hv
      have hdelta : QuotientGroup.mk (v⁻¹ * u) = QuotientGroup.mk (1 : G) :=
        QuotientGroup.mk_eq_one_iff.mpr hv
      simp [inducedAction, identityLeftCosetDelta, Pi.single_apply,
        MulAction.Quotient.smul_mk, hv, hvv, hdelta]
    · have hdelta : (QuotientGroup.mk (s := H) (v⁻¹ * u)) ≠
          QuotientGroup.mk (s := H) (1 : G) := by
        intro heq
        exact hv (QuotientGroup.mk_eq_one_iff.mp heq)
      simp [inducedAction, identityLeftCosetDelta,
        MulAction.Quotient.smul_mk, hv, hdelta, p]
  let instH := Fintype.ofFinite H
  let e : H ≃ ↥(Finset.univ.filter p) := {
    toFun := fun h => ⟨u * (h : G)⁻¹, by simp [p, h.property]⟩
    invFun := fun v => ⟨v.1⁻¹ * u, by
      have hv : p v.1 := (Finset.mem_filter.mp v.property).2
      exact hv⟩
    left_inv := fun h => by ext; simp
    right_inv := fun v => by ext; simp }
  have hcard : (Finset.univ.filter p).card = Nat.card H := by
    calc
      (Finset.univ.filter p).card = Fintype.card ↥(Finset.univ.filter p) :=
        (Fintype.card_coe _).symm
      _ = @Fintype.card H instH :=
        (@Fintype.card_congr H ↥(Finset.univ.filter p) instH inferInstance e).symm
      _ = Nat.card H := (@Nat.card_eq_fintype_card H instH).symm
  calc
    (∑ v : G, f (QuotientGroup.mk v) *
      inducedAction v (identityLeftCosetDelta H) (QuotientGroup.mk u)) =
        ∑ v : G, if p v then f (QuotientGroup.mk u) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      exact hterm v
    _ = ∑ _v ∈ Finset.univ.filter p, f (QuotientGroup.mk u) := by
      simpa using (Finset.sum_filter (s := Finset.univ) p
        (fun _ => f (QuotientGroup.mk u))).symm
    _ = (Finset.univ.filter p).card • f (QuotientGroup.mk u) := Finset.sum_const _
    _ = (Nat.card H : ℂ) * f (QuotientGroup.mk u) := by
      rw [hcard]
      simp [nsmul_eq_mul]

theorem eq_normalized_sum_inducedAction_identityLeftCosetDelta [Fintype G] {H : Subgroup G}
    (f : G ⧸ H → ℂ) :
    f = (Nat.card H : ℂ)⁻¹ • ∑ v : G,
      f (QuotientGroup.mk v) • inducedAction v (identityLeftCosetDelta H) := by
  classical
  have hH : (Nat.card H : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := H)).ne'
  funext q
  refine QuotientGroup.induction_on q ?_
  intro u
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [sum_mul_inducedAction_identityLeftCosetDelta]
  rw [← mul_assoc, inv_mul_cancel₀ hH, one_mul]

theorem linearMap_apply_eq_normalized_sum [Fintype G] {H K : Subgroup G}
    (phi : (G ⧸ H → ℂ) →ₗ[ℂ] (G ⧸ K → ℂ))
    (hphi : Equivariant (G := G) phi) (f : G ⧸ H → ℂ) (u : G) :
    phi f (QuotientGroup.mk u) = (Nat.card H : ℂ)⁻¹ *
      ∑ v : G, f (QuotientGroup.mk v) * converseKernelValue H K phi (v⁻¹ * u) := by
  classical
  conv_lhs => rw [eq_normalized_sum_inducedAction_identityLeftCosetDelta f]
  simp only [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [apply_inducedAction_identityLeftCosetDelta phi hphi]

theorem finite_singleLayer_converse {G : Type*} [Group G] [Fintype G]
    (H K : Subgroup G) (phi : (G ⧸ H → ℂ) →ₗ[ℂ] (G ⧸ K → ℂ)) :
    Equivariant (G := G) phi → ∃ χ : DoubleCoset H K → ℂ, ∀ f u,
      phi f (QuotientGroup.mk u) = quotientConvolution H K f χ u := by
  classical
  intro hphi
  let F : G → ℂ := fun u => (Nat.card H : ℂ)⁻¹ * converseKernelValue H K phi u
  have hF : ∀ (g : G) (h : H) (k : K), F ((h : G) * g * (k : G)) = F g := by
    intro g h k
    dsimp [F]
    rw [converseKernelValue_mul_right phi ((h : G) * g) k,
      converseKernelValue_mul_left phi hphi g h]
  let χ : DoubleCoset H K → ℂ := descendDoubleCoset F hF
  refine ⟨χ, ?_⟩
  intro f u
  let e : G ≃ G := {
    toFun := fun w => u * w⁻¹
    invFun := fun v => v⁻¹ * u
    left_inv := fun w => by dsimp; simp [mul_assoc]
    right_inv := fun v => by dsimp; simp }
  have hreindex :
      (∑ v : G, f (QuotientGroup.mk v) * converseKernelValue H K phi (v⁻¹ * u)) =
        ∑ w : G, f (QuotientGroup.mk (u * w⁻¹)) * converseKernelValue H K phi w := by
    rw [← e.sum_comp (fun v => f (QuotientGroup.mk v) *
      converseKernelValue H K phi (v⁻¹ * u))]
    apply Finset.sum_congr rfl
    intro w _
    dsimp [e]
    simp
  rw [linearMap_apply_eq_normalized_sum phi hphi f u, hreindex]
  calc
    (Nat.card H : ℂ)⁻¹ * ∑ w : G, f (QuotientGroup.mk (u * w⁻¹)) *
        converseKernelValue H K phi w =
        ∑ w : G, f (QuotientGroup.mk (u * w⁻¹)) * F w := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      dsimp [F]
      ring
    _ = quotientConvolution H K f χ u := rfl

end CompactGroupCNN.Finite
