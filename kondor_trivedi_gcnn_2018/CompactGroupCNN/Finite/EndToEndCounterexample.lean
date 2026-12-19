module

public import CompactGroupCNN.Finite.Multilayer
public import CompactGroupCNN.Finite.MultilayerConverse
public import CompactGroupCNN.Finite.QuotientConvolution

@[expose] public section

namespace CompactGroupCNN.Finite

namespace EndToEndCounterexample

open CompactGroupCNN

abbrev G := Multiplicative (ZMod 2)

def g : G := Multiplicative.ofAdd (1 : ZMod 2)

theorem g_sq_eq_one : g * g = 1 := by
  calc
    g * g = Multiplicative.ofAdd ((1 : ZMod 2) + (1 : ZMod 2)) := rfl
    _ = Multiplicative.ofAdd (0 : ZMod 2) := by
      have h : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h]
    _ = 1 := rfl

theorem g_inv_eq_g : g⁻¹ = g := by
  apply inv_eq_iff_mul_eq_one.mpr
  exact g_sq_eq_one

theorem g_ne_one : g ≠ 1 := by
  intro h
  have hzero : (1 : ZMod 2) = 0 := by
    simpa [g] using congrArg Multiplicative.toAdd h
  have hone_ne_zero : (1 : ZMod 2) ≠ 0 := by decide
  exact hone_ne_zero hzero

theorem mk_injective_bot (a b : G) :
    (QuotientGroup.mk a : G ⧸ (⊥ : Subgroup G)) = QuotientGroup.mk b ↔ a = b := by
  constructor
  · intro h
    have hmem := QuotientGroup.eq.mp h
    have hone : a⁻¹ * b = 1 := by simpa using hmem
    have h_eq : b = a := by
      calc
        b = 1 * b := by simp
        _ = (a * a⁻¹) * b := by simp
        _ = a * (a⁻¹ * b) := by group
        _ = a * 1 := by rw [hone]
        _ = a := by simp
    rw [h_eq]
  · intro h; rw [h]

theorem mk_one_ne_mk_g :
    (QuotientGroup.mk (1 : G) : G ⧸ (⊥ : Subgroup G)) ≠ QuotientGroup.mk g := by
  intro h
  have h_eq := (mk_injective_bot 1 g).mp h
  exact g_ne_one h_eq.symm

def phi0 : ((G ⧸ (⊥ : Subgroup G)) → ℂ) → ((G ⧸ (⊥ : Subgroup G)) → ℂ) :=
  fun _ _ => 0

def phi1 : ((G ⧸ (⊥ : Subgroup G)) → ℂ) → ((G ⧸ (⊥ : Subgroup G)) → ℂ) :=
  fun f _ => f (QuotientGroup.mk 1) - f (QuotientGroup.mk g)

def sigma : ℂ → ℂ := fun z => z + 1

def N : Network G ℂ 2 where
  H _ := ⊥
  φ ℓ := match ℓ with
    | 0 => phi0
    | 1 => phi1
  σ _ := sigma

theorem N_activationEquivariant : N.toGeneric.ActivationEquivariant := by
  intro h input f f' hf hf' ℓ
  dsimp [CompactGroupCNN.Network.IsActivation, N, Network.toGeneric, phi0, phi1, sigma] at hf hf'
  rcases hf with ⟨hf0, hf_succ⟩
  rcases hf' with ⟨hf'0, hf'_succ⟩
  have hf1 := hf_succ 0
  have hf2 := hf_succ 1
  have hf'1 := hf'_succ 0
  have hf'2 := hf'_succ 1
  dsimp [phi0, phi1, sigma] at hf1 hf2 hf'1 hf'2
  have hf1_const : f 1 = fun (_ : G ⧸ (⊥ : Subgroup G)) => (1 : ℂ) := by
    rw [hf1]
    ext q
    dsimp [phi0, sigma, pointwise]
    norm_num
  have hf'1_const : f' 1 = fun (_ : G ⧸ (⊥ : Subgroup G)) => (1 : ℂ) := by
    rw [hf'1]
    ext q
    dsimp [phi0, sigma, pointwise]
    norm_num
  have hf2_const : f 2 = fun (_ : G ⧸ (⊥ : Subgroup G)) => (1 : ℂ) := by
    rw [hf2, hf1_const]
    ext q
    dsimp [phi1, sigma, pointwise]
    norm_num
  have hf'2_const : f' 2 = fun (_ : G ⧸ (⊥ : Subgroup G)) => (1 : ℂ) := by
    rw [hf'2, hf'1_const]
    ext q
    dsimp [phi1, sigma, pointwise]
    norm_num
  fin_cases ℓ <;> dsimp [N, Network.toGeneric, phi0, phi1, sigma] at *
  · rw [hf'0, hf0]
  · rw [hf'1_const, hf1_const]
    ext q
    simp [inducedAction]
  · rw [hf'2_const, hf2_const]
    ext q
    simp [inducedAction]

noncomputable def f_counter : (G ⧸ (⊥ : Subgroup G)) → ℂ := by
  classical
  exact fun q => if q = QuotientGroup.mk (1 : G) then 0 else 1

theorem f_counter_mk_one : f_counter (QuotientGroup.mk (1 : G)) = 0 := by
  classical
  simp [f_counter]

theorem f_counter_mk_g : f_counter (QuotientGroup.mk g) = 1 := by
  classical
  dsimp [f_counter]
  have hne : (QuotientGroup.mk g : G ⧸ (⊥ : Subgroup G)) ≠ (1 : G ⧸ (⊥ : Subgroup G)) := by
    intro h
    apply mk_one_ne_mk_g
    exact h.symm
  simp [hne]

theorem inducedAction_g_f_counter_mk_one :
    inducedAction g f_counter (QuotientGroup.mk (1 : G)) = 1 := by
  classical
  rw [inducedAction]
  have h : g⁻¹ • (QuotientGroup.mk (1 : G) : G ⧸ (⊥ : Subgroup G)) = QuotientGroup.mk g := by
    rw [g_inv_eq_g]
    rfl
  rw [h]
  exact f_counter_mk_g

theorem inducedAction_g_f_counter_mk_g :
    inducedAction g f_counter (QuotientGroup.mk g) = 0 := by
  classical
  rw [inducedAction]
  have h : g⁻¹ • (QuotientGroup.mk g : G ⧸ (⊥ : Subgroup G)) = QuotientGroup.mk (1 : G) := by
    rw [g_inv_eq_g]
    calc
      g • (QuotientGroup.mk g : G ⧸ (⊥ : Subgroup G)) = QuotientGroup.mk (g * g) := rfl
      _ = QuotientGroup.mk (1 : G) := by rw [g_sq_eq_one]
  rw [h]
  exact f_counter_mk_one

theorem phi1_not_equivariant : ¬ Equivariant (G := G) phi1 := by
  intro h
  have h_eq := h g f_counter
  have h_at_mk1 := congrFun h_eq (QuotientGroup.mk (1 : G))
  dsimp [phi1] at h_at_mk1
  have h_contra : (1 : ℂ) = (-1 : ℂ) := by
    calc
      (1 : ℂ) = (inducedAction g f_counter) (QuotientGroup.mk (1 : G)) -
          (inducedAction g f_counter) (QuotientGroup.mk g) := by
        rw [inducedAction_g_f_counter_mk_one, inducedAction_g_f_counter_mk_g]
        norm_num
      _ = inducedAction g (phi1 f_counter) (QuotientGroup.mk (1 : G)) := by
        simpa [phi1] using h_at_mk1
      _ = (-1 : ℂ) := by
        dsimp [phi1, inducedAction]
        have h_one : f_counter (1 : G ⧸ (⊥ : Subgroup G)) = 0 := by
          simpa using f_counter_mk_one
        have h_g : f_counter (QuotientGroup.mk g : G ⧸ (⊥ : Subgroup G)) = 1 :=
          f_counter_mk_g
        simp [h_one, h_g]
  norm_num at h_contra

theorem N_notIsConvolutional : ¬ N.IsConvolutional := by
  intro hconv
  rcases hconv with ⟨χ, hχ⟩
  dsimp [N] at χ hχ
  have h_phi1_eq : phi1 = quotientConvLayer (⊥ : Subgroup G) (⊥ : Subgroup G) (χ 1) := by
    ext f x
    refine QuotientGroup.induction_on x ?_
    intro u
    dsimp [phi1]
    have h := hχ 1 f u
    dsimp [phi0, phi1] at h
    rw [h, quotientConvLayer_mk]
  have h_equiv : Equivariant (G := G) phi1 := by
    rw [h_phi1_eq]
    exact quotientConvLayer_equivariant (⊥ : Subgroup G) (⊥ : Subgroup G) (χ 1)
  exact phi1_not_equivariant h_equiv

theorem sigma_injective : Function.Injective sigma := by
  intro a b h
  exact add_right_cancel h

theorem sigma_not_isLinearMap : ¬ IsLinearMap ℂ sigma := by
  intro h
  have hzero := h.map_zero
  norm_num [sigma] at hzero

theorem phi0_isLinearMap : IsLinearMap ℂ phi0 := by
  constructor
  · intro f₁ f₂
    funext x
    norm_num [phi0]
  · intro c f
    funext x
    norm_num [phi0]

theorem phi1_isLinearMap : IsLinearMap ℂ phi1 := by
  constructor
  · intro f₁ f₂
    funext x
    simp [phi1]
    ring
  · intro c f
    funext x
    simp [phi1]
    ring

theorem N_layerwiseLinear : N.LayerwiseLinear := by
  intro ℓ
  fin_cases ℓ
  · exact phi0_isLinearMap
  · exact phi1_isLinearMap

theorem N_layerwiseInjective : N.LayerwiseInjective := by
  intro ℓ
  fin_cases ℓ <;> exact sigma_injective

theorem N_notFullLayerEquivariant : ¬ N.FullLayerEquivariant := by
  intro h
  apply phi1_not_equivariant
  apply equivariant_of_pointwise_comp_injective sigma_injective
  exact h 1

end EndToEndCounterexample

end CompactGroupCNN.Finite
