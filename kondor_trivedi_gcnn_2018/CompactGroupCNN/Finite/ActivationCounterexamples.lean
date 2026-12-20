module

public import CompactGroupCNN.Finite.EndToEndCounterexample

@[expose] public section

namespace CompactGroupCNN.Finite

open CompactGroupCNN

namespace ActivationCounterexamples

open EndToEndCounterexample

/-!
# Activation counterexamples for the finite-group converse theorems

This module formalizes three independently checked counterexamples that
probe which hypotheses of the converse theorems are essential.  All three
reuse the two-element group `G = Multiplicative (ZMod 2)`, its nontrivial
element `g`, and the linear preactivations `phi0 = 0`,
`phi1(f)(x) = f(1) - f(g)` from `EndToEndCounterexample`.

## Overview

* `SquareActivation`: a two-layer `ℂ`-network with the noninjective activation
  `σ(z) = z²`.  It is layerwise linear, **full-layer equivariant**, and
  end-to-end activation equivariant, yet **not convolutional** — so the
  injectivity hypothesis of `Network.isConvolutional_of_fullLayerEquivariant`
  cannot be dropped.
* `ReLUActivation`: a two-layer `ℝ`-network with ordinary ReLU
  `σ(z) = max z 0`.  It is layerwise linear and end-to-end activation
  equivariant, yet not convolutional.  Crucially its full layer-1 map is
  **not** equivariant (`relu_fullLayer1_not_equivariant`), so this example
  does **not** refute the full-layer converse question for ReLU networks.
* `PointwiseSquare`: the pointwise square map on `ℂ`-valued functions, an
  equivariant but non-convolutional *nonlinear* map.  The paper assumes linear
  preactivations (its Definition 1), so this does not contradict the converse
  theorems.
-/

/-! ### Shared helpers: induced action of `g` on the two points of `G ⧸ ⊥` -/

/-- The induced action of the nontrivial element `g` on the bare identity
coset `(1 : G ⧸ ⊥)` evaluates `f` at `QuotientGroup.mk g`.  Generic in the
scalar type `R`. -/
theorem inducedAction_g_apply_one {R : Type*} (f : (G ⧸ (⊥ : Subgroup G)) → R) :
    inducedAction g f (1 : G ⧸ (⊥ : Subgroup G)) = f (QuotientGroup.mk g) := by
  rw [inducedAction]
  have h : g⁻¹ • (1 : G ⧸ (⊥ : Subgroup G)) = QuotientGroup.mk g := by
    rw [g_inv_eq_g]
    rfl
  rw [h]

/-- The induced action of `g` on the coset `QuotientGroup.mk g` evaluates `f`
at the bare identity coset `(1 : G ⧸ ⊥)`.  Generic in the scalar type `R`. -/
theorem inducedAction_g_apply_mk_g {R : Type*} (f : (G ⧸ (⊥ : Subgroup G)) → R) :
    inducedAction g f (QuotientGroup.mk g) = f (1 : G ⧸ (⊥ : Subgroup G)) := by
  rw [inducedAction]
  have h : g⁻¹ • (QuotientGroup.mk g : G ⧸ (⊥ : Subgroup G)) =
      (1 : G ⧸ (⊥ : Subgroup G)) := by
    rw [g_inv_eq_g]
    calc
      g • (QuotientGroup.mk g : G ⧸ (⊥ : Subgroup G)) = QuotientGroup.mk (g * g) := rfl
      _ = QuotientGroup.mk (1 : G) := by rw [g_sq_eq_one]
      _ = (1 : G ⧸ (⊥ : Subgroup G)) := rfl
  rw [h]

namespace SquareActivation

/-!
## Counterexample A: noninjective square activation `σ(z) = z²` over `ℂ`

Same group `G = Multiplicative (ZMod 2)` and linear preactivations `phi0 = 0`,
`phi1(f)(x) = f(1) - f(g)` as in `EndToEndCounterexample`, but with activation
`σ(z) = z²` (noninjective on `ℂ`).  The full layer `σ ∘ phi1` **is**
equivariant — the sign flip of `phi1` under translation by `g` is killed by
squaring — so this network is layerwise linear and full-layer equivariant yet
not convolutional.  Hence the injectivity hypothesis of
`Network.isConvolutional_of_fullLayerEquivariant` cannot be dropped.
-/

/-- The square activation `σ(z) = z²` on `ℂ`. -/
def sigmaSq : ℂ → ℂ := fun z => z ^ 2

/-- The two-layer complex network with preactivations `phi0`, `phi1` and
square activation `sigmaSq`. -/
def squareNet : Network G ℂ 2 where
  H _ := ⊥
  φ ℓ := match ℓ with
    | 0 => phi0
    | 1 => phi1
  σ _ := sigmaSq

/-- `σ(z) = z²` is not injective on `ℂ`: `1² = (-1)²`. -/
theorem sigmaSq_not_injective : ¬ Function.Injective sigmaSq := by
  intro h
  have hcontra : (1 : ℂ) = -1 := h (by norm_num [sigmaSq] : sigmaSq (1 : ℂ) = sigmaSq (-1))
  norm_num at hcontra

/-- `squareNet` is not layerwise injective because `sigmaSq` is not injective. -/
theorem squareNet_not_layerwiseInjective : ¬ squareNet.LayerwiseInjective := by
  intro h
  have hinj := h 0
  dsimp [squareNet] at hinj
  exact sigmaSq_not_injective hinj

/-- `squareNet` is layerwise linear: both preactivations `phi0` and `phi1`
are `ℂ`-linear (reused from `EndToEndCounterexample`). -/
theorem squareNet_layerwiseLinear : squareNet.LayerwiseLinear := by
  intro ℓ
  fin_cases ℓ
  · exact phi0_isLinearMap
  · exact phi1_isLinearMap

/-- The full layer-0 map `fun f => pointwise sigmaSq (phi0 f)` is equivariant
(it is constant zero). -/
theorem fullLayer0_equivariant :
    Equivariant (G := G) (X := G ⧸ (⊥ : Subgroup G)) (Y := G ⧸ (⊥ : Subgroup G))
      (R := ℂ) (S := ℂ) (fun f => pointwise sigmaSq (phi0 f)) := by
  intro g' f
  funext x
  dsimp [phi0, sigmaSq, pointwise, inducedAction]

/-- The full layer-1 map `fun f => pointwise sigmaSq (phi1 f)` is equivariant:
translation by `g` negates the preactivation `phi1 f`, and squaring kills the
sign. -/
theorem fullLayer1_equivariant :
    Equivariant (G := G) (X := G ⧸ (⊥ : Subgroup G)) (Y := G ⧸ (⊥ : Subgroup G))
      (R := ℂ) (S := ℂ) (fun f => pointwise sigmaSq (phi1 f)) := by
  intro g' f
  have hcases : ∀ x : G, x = 1 ∨ x = g := by decide
  rcases hcases g' with (rfl | rfl)
  · simp [inducedAction_one]
  · funext x
    refine QuotientGroup.induction_on x ?_
    intro u
    dsimp
    have hL : pointwise sigmaSq (phi1 (inducedAction g f)) (QuotientGroup.mk u) =
        (f (QuotientGroup.mk g) - f (1 : G ⧸ (⊥ : Subgroup G))) ^ 2 := by
      dsimp [pointwise, sigmaSq, phi1]
      rw [inducedAction_g_apply_one, inducedAction_g_apply_mk_g]
    have hR : inducedAction g (pointwise sigmaSq (phi1 f)) (QuotientGroup.mk u) =
        (f (1 : G ⧸ (⊥ : Subgroup G)) - f (QuotientGroup.mk g)) ^ 2 := by
      rw [inducedAction]
      dsimp [pointwise, sigmaSq, phi1]
    rw [hL, hR]
    ring

/-- `squareNet` is full-layer equivariant: each full layer `σ ∘ φ` is
equivariant, even though `phi1` itself is not. -/
theorem squareNet_fullLayerEquivariant : squareNet.FullLayerEquivariant := by
  intro ℓ
  fin_cases ℓ <;> dsimp [squareNet] at *
  · exact fullLayer0_equivariant
  · exact fullLayer1_equivariant

/-- `squareNet` is end-to-end activation equivariant.  Since `phi0 = 0` and
`sigmaSq 0 = 0`, every post-input activation is forced to be the constant zero
function, which is invariant under `inducedAction`; equivariance is therefore
vacuous beyond the input layer. -/
theorem squareNet_activationEquivariant : squareNet.toGeneric.ActivationEquivariant := by
  intro h input f f' hf hf' ℓ
  dsimp [CompactGroupCNN.Network.IsActivation, squareNet, Network.toGeneric, phi0, phi1,
    sigmaSq] at hf hf'
  rcases hf with ⟨hf0, hf_succ⟩
  rcases hf' with ⟨hf'0, hf'_succ⟩
  have hf1 := hf_succ 0
  have hf2 := hf_succ 1
  have hf'1 := hf'_succ 0
  have hf'2 := hf'_succ 1
  dsimp [phi0, phi1, sigmaSq] at hf1 hf2 hf'1 hf'2
  have hf1_const : f 1 = fun (_ : G ⧸ (⊥ : Subgroup G)) => (0 : ℂ) := by
    rw [hf1]
    ext q
    dsimp [phi0, sigmaSq, pointwise]
    norm_num
  have hf'1_const : f' 1 = fun (_ : G ⧸ (⊥ : Subgroup G)) => (0 : ℂ) := by
    rw [hf'1]
    ext q
    dsimp [phi0, sigmaSq, pointwise]
    norm_num
  have hf2_const : f 2 = fun (_ : G ⧸ (⊥ : Subgroup G)) => (0 : ℂ) := by
    rw [hf2, hf1_const]
    ext q
    dsimp [phi1, sigmaSq, pointwise]
    norm_num
  have hf'2_const : f' 2 = fun (_ : G ⧸ (⊥ : Subgroup G)) => (0 : ℂ) := by
    rw [hf'2, hf'1_const]
    ext q
    dsimp [phi1, sigmaSq, pointwise]
    norm_num
  fin_cases ℓ <;> dsimp [squareNet, Network.toGeneric, phi0, phi1, sigmaSq] at *
  · rw [hf'0, hf0]
  · rw [hf'1_const, hf1_const]
    ext q
    simp [inducedAction]
  · rw [hf'2_const, hf2_const]
    ext q
    simp [inducedAction]

/-- `squareNet` is not convolutional: if it were, `phi1` would equal a
quotient convolution layer, hence be equivariant, contradicting
`phi1_not_equivariant`. -/
theorem squareNet_notIsConvolutional : ¬ squareNet.IsConvolutional := by
  intro hconv
  rcases hconv with ⟨χ, hχ⟩
  dsimp [squareNet] at χ hχ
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

end SquareActivation

namespace ReLUActivation

/-!
## Counterexample B: ordinary ReLU activation `σ(z) = max z 0` over `ℝ`

The same collapse mechanism as in `EndToEndCounterexample`, now with real
scalars and ordinary ReLU: `phi0R = 0` forces every post-input activation to
be the constant `σ(0) = 0`, and `phi1R` vanishes on constants.  End-to-end
activation equivariance is therefore vacuous beyond invariance of constants,
for **any** pointwise `σ`.  The network is layerwise linear and end-to-end
equivariant yet not convolutional.

**This example does not refute the full-layer ReLU question.**  Unlike the
square activation, ReLU is not even, so the full layer-1 map
`fun f => pointwise sigmaReLU (phi1R f)` is **not** equivariant
(`relu_fullLayer1_not_equivariant`).  The full-layer converse hypothesis fails
here, so the example is consistent with the full-layer converse for ReLU
networks.
-/

/-- The zero preactivation over `ℝ`. -/
def phi0R : ((G ⧸ (⊥ : Subgroup G)) → ℝ) → ((G ⧸ (⊥ : Subgroup G)) → ℝ) := fun _ _ => 0

/-- The difference preactivation `phi1R(f)(x) = f(1) - f(g)` over `ℝ`. -/
def phi1R : ((G ⧸ (⊥ : Subgroup G)) → ℝ) → ((G ⧸ (⊥ : Subgroup G)) → ℝ) :=
  fun f _ => f (QuotientGroup.mk 1) - f (QuotientGroup.mk g)

/-- Ordinary ReLU activation `σ(z) = max z 0` on `ℝ`. -/
def sigmaReLU : ℝ → ℝ := fun z => max z 0

/-- The two-layer real network with preactivations `phi0R`, `phi1R` and ReLU
activation `sigmaReLU`. -/
def reluNet : Network G ℝ 2 where
  H _ := ⊥
  φ ℓ := match ℓ with
    | 0 => phi0R
    | 1 => phi1R
  σ _ := sigmaReLU

/-- ReLU is not injective: `max 0 0 = max (-1) 0 = 0`. -/
theorem sigmaReLU_not_injective : ¬ Function.Injective sigmaReLU := by
  intro h
  have hcontra : (0 : ℝ) = -1 := h (by simp [sigmaReLU] : sigmaReLU (0 : ℝ) = sigmaReLU (-1))
  norm_num at hcontra

/-- `reluNet`'s activations are not all injective (ReLU is not injective).
Stated directly because `Network.LayerwiseInjective` is specialized to `ℂ`. -/
theorem reluNet_not_layerwiseInjective : ¬ ∀ ℓ : Fin 2, Function.Injective (reluNet.σ ℓ) := by
  intro h
  have hinj := h 0
  dsimp [reluNet] at hinj
  exact sigmaReLU_not_injective hinj

/-- `phi0R` is `ℝ`-linear. -/
theorem phi0R_isLinearMap : IsLinearMap ℝ phi0R := by
  constructor
  · intro f₁ f₂
    funext x
    simp [phi0R]
  · intro c f
    funext x
    simp [phi0R]

/-- `phi1R` is `ℝ`-linear. -/
theorem phi1R_isLinearMap : IsLinearMap ℝ phi1R := by
  constructor
  · intro f₁ f₂
    funext x
    simp [phi1R]
    ring
  · intro c f
    funext x
    simp [phi1R]
    ring

/-- `reluNet` is layerwise linear over `ℝ`: each preactivation is an
`IsLinearMap ℝ`.  Stated directly because `Network.LayerwiseLinear` is
specialized to `ℂ`. -/
theorem reluNet_layerwiseLinear : ∀ ℓ : Fin 2, IsLinearMap ℝ (reluNet.φ ℓ) := by
  intro ℓ
  fin_cases ℓ
  · exact phi0R_isLinearMap
  · exact phi1R_isLinearMap

/-- A real-valued function on `G ⧸ ⊥` separating the two cosets: `0` at the
identity coset and `1` at `QuotientGroup.mk g`. -/
noncomputable def fCounterR : (G ⧸ (⊥ : Subgroup G)) → ℝ := by
  classical
  exact fun q => if q = QuotientGroup.mk (1 : G) then 0 else 1

theorem fCounterR_mk_one : fCounterR (QuotientGroup.mk (1 : G)) = 0 := by
  classical
  simp [fCounterR]

theorem fCounterR_mk_g : fCounterR (QuotientGroup.mk g) = 1 := by
  classical
  dsimp [fCounterR]
  have hne : (QuotientGroup.mk g : G ⧸ (⊥ : Subgroup G)) ≠ (1 : G ⧸ (⊥ : Subgroup G)) := by
    intro h
    apply mk_one_ne_mk_g
    exact h.symm
  simp [hne]

/-- Value of `fCounterR` at the bare identity coset (definitionally
`QuotientGroup.mk 1`). -/
theorem fCounterR_one : fCounterR (1 : G ⧸ (⊥ : Subgroup G)) = 0 := by
  simpa using fCounterR_mk_one

/-- `inducedAction g fCounterR` at the identity coset `(1 : G ⧸ ⊥)` is `1`.
Stated with the bare `1` (definitionally `QuotientGroup.mk 1`) so that it
matches the normal form produced by `dsimp [phi1R]`. -/
theorem inducedAction_g_fCounterR_one :
    inducedAction g fCounterR (1 : G ⧸ (⊥ : Subgroup G)) = 1 := by
  simpa [fCounterR_mk_g] using inducedAction_g_apply_one fCounterR

/-- `inducedAction g fCounterR` at `QuotientGroup.mk g` is `0`. -/
theorem inducedAction_g_fCounterR_mk_g :
    inducedAction g fCounterR (QuotientGroup.mk g) = 0 := by
  simpa [fCounterR_one] using inducedAction_g_apply_mk_g fCounterR

/-- `phi1R` is not equivariant: translating `fCounterR` by `g` swaps its two
values, flipping the sign of the difference. -/
theorem phi1R_not_equivariant : ¬ Equivariant (G := G) phi1R := by
  intro h
  have h_eq := h g fCounterR
  have h_at_mk1 := congrFun h_eq (QuotientGroup.mk (1 : G))
  dsimp [phi1R] at h_at_mk1
  have h_contra : (1 : ℝ) = (-1 : ℝ) := by
    calc
      (1 : ℝ) = (inducedAction g fCounterR) (1 : G ⧸ (⊥ : Subgroup G)) -
          (inducedAction g fCounterR) (QuotientGroup.mk g) := by
        rw [inducedAction_g_fCounterR_one, inducedAction_g_fCounterR_mk_g]
        norm_num
      _ = inducedAction g (phi1R fCounterR) (QuotientGroup.mk (1 : G)) := by
        simpa [phi1R] using h_at_mk1
      _ = (-1 : ℝ) := by
        dsimp [phi1R, inducedAction]
        simp [fCounterR_one, fCounterR_mk_g]
  norm_num at h_contra

/-- `reluNet` is end-to-end activation equivariant: `phi0R = 0` and
`sigmaReLU 0 = 0` force every post-input activation to be the constant zero
function, which is invariant under `inducedAction`. -/
theorem reluNet_activationEquivariant : reluNet.toGeneric.ActivationEquivariant := by
  intro h input f f' hf hf' ℓ
  dsimp [CompactGroupCNN.Network.IsActivation, reluNet, Network.toGeneric, phi0R, phi1R,
    sigmaReLU] at hf hf'
  rcases hf with ⟨hf0, hf_succ⟩
  rcases hf' with ⟨hf'0, hf'_succ⟩
  have hf1 := hf_succ 0
  have hf2 := hf_succ 1
  have hf'1 := hf'_succ 0
  have hf'2 := hf'_succ 1
  dsimp [phi0R, phi1R, sigmaReLU] at hf1 hf2 hf'1 hf'2
  have hf1_const : f 1 = fun (_ : G ⧸ (⊥ : Subgroup G)) => (0 : ℝ) := by
    rw [hf1]
    ext q
    dsimp [phi0R, sigmaReLU, pointwise]
    simp
  have hf'1_const : f' 1 = fun (_ : G ⧸ (⊥ : Subgroup G)) => (0 : ℝ) := by
    rw [hf'1]
    ext q
    dsimp [phi0R, sigmaReLU, pointwise]
    simp
  have hf2_const : f 2 = fun (_ : G ⧸ (⊥ : Subgroup G)) => (0 : ℝ) := by
    rw [hf2, hf1_const]
    ext q
    dsimp [phi1R, sigmaReLU, pointwise]
    simp
  have hf'2_const : f' 2 = fun (_ : G ⧸ (⊥ : Subgroup G)) => (0 : ℝ) := by
    rw [hf'2, hf'1_const]
    ext q
    dsimp [phi1R, sigmaReLU, pointwise]
    simp
  fin_cases ℓ <;> dsimp [reluNet, Network.toGeneric, phi0R, phi1R, sigmaReLU] at *
  · rw [hf'0, hf0]
  · rw [hf'1_const, hf1_const]
    ext q
    simp [inducedAction]
  · rw [hf'2_const, hf2_const]
    ext q
    simp [inducedAction]

/-- `reluNet` is not convolutional: if it were, `phi1R` would equal a
quotient convolution layer, hence be equivariant, contradicting
`phi1R_not_equivariant`. -/
theorem reluNet_notIsConvolutional : ¬ reluNet.IsConvolutional := by
  intro hconv
  rcases hconv with ⟨χ, hχ⟩
  dsimp [reluNet] at χ hχ
  have h_phi1_eq : phi1R = quotientConvLayer (⊥ : Subgroup G) (⊥ : Subgroup G) (χ 1) := by
    ext f x
    refine QuotientGroup.induction_on x ?_
    intro u
    dsimp [phi1R]
    have h := hχ 1 f u
    dsimp [phi0R, phi1R] at h
    rw [h, quotientConvLayer_mk]
  have h_equiv : Equivariant (G := G) phi1R := by
    rw [h_phi1_eq]
    exact quotientConvLayer_equivariant (⊥ : Subgroup G) (⊥ : Subgroup G) (χ 1)
  exact phi1R_not_equivariant h_equiv

/-- **The full layer-1 ReLU map is not equivariant.**  ReLU is not even:
evaluating at `fCounterR` and translating by `g` gives `max (1 - 0) 0 = 1` on
the left but `max (0 - 1) 0 = 0` on the right.  Consequently `reluNet` does
**not** satisfy a full-layer equivariance hypothesis, so this example does not
refute the full-layer converse question for ReLU networks.  (Stated directly
because `Network.FullLayerEquivariant` is specialized to `ℂ`.) -/
theorem relu_fullLayer1_not_equivariant :
    ¬ Equivariant (G := G) (X := G ⧸ (⊥ : Subgroup G)) (Y := G ⧸ (⊥ : Subgroup G))
      (R := ℝ) (S := ℝ) (fun f => pointwise sigmaReLU (phi1R f)) := by
  intro h
  have h_eq := h g fCounterR
  have h_at := congrFun h_eq (QuotientGroup.mk (1 : G))
  -- LHS = max ((inducedAction g fCounterR)(1) - (inducedAction g fCounterR)(↑g)) 0
  --      = max (1 - 0) 0 = 1
  have hL : (fun f => pointwise sigmaReLU (phi1R f)) (inducedAction g fCounterR)
      (QuotientGroup.mk (1 : G)) = (1 : ℝ) := by
    dsimp [pointwise, sigmaReLU, phi1R]
    rw [inducedAction_g_fCounterR_one, inducedAction_g_fCounterR_mk_g]
    norm_num
  -- RHS = max (fCounterR(1) - fCounterR(↑g)) 0 = max (0 - 1) 0 = 0
  have hR : inducedAction g ((fun f => pointwise sigmaReLU (phi1R f)) fCounterR)
      (QuotientGroup.mk (1 : G)) = (0 : ℝ) := by
    rw [inducedAction]
    have h : g⁻¹ • (QuotientGroup.mk (1 : G) : G ⧸ (⊥ : Subgroup G)) = QuotientGroup.mk g := by
      rw [g_inv_eq_g]
      rfl
    rw [h]
    dsimp [pointwise, sigmaReLU, phi1R]
    rw [fCounterR_one, fCounterR_mk_g]
    norm_num
  rw [hL, hR] at h_at
  norm_num at h_at

/-- `reluNet` is **not** full-layer equivariant: its full layer-1 map is not
equivariant (`relu_fullLayer1_not_equivariant`).  Packaged as a single
`¬ ∀ ℓ, …` statement mirroring `Network.FullLayerEquivariant` — which is
specialized to `ℂ` in `MultilayerConverse`, so it is stated directly here for
the `ℝ` network.  This is the precise sense in which the ReLU example does
**not** refute the full-layer converse question: the full-layer equivariance
hypothesis fails. -/
theorem reluNet_not_fullLayerEquivariant :
    ¬ ∀ ℓ : Fin 2,
      Equivariant (G := G) (X := G ⧸ reluNet.H ℓ.castSucc) (Y := G ⧸ reluNet.H ℓ.succ)
        (R := ℝ) (S := ℝ) (fun f => pointwise (reluNet.σ ℓ) (reluNet.φ ℓ f)) := by
  intro h
  have h1 := h 1
  dsimp [reluNet] at h1
  exact relu_fullLayer1_not_equivariant h1

end ReLUActivation

namespace PointwiseSquare

/-!
## Counterexample C: a nonlinear equivariant map that is not convolutional

The pointwise square map `f ↦ (x ↦ (f x)²)` on `ℂ`-valued functions over
`G ⧸ ⊥` is equivariant (every pointwise map is, by `pointwise_equivariant`)
but not linear, hence not convolutional: a convolutional layer is linear in
`f`, while squaring is not (`(2f)² = 4f² ≠ 2f²`).

**The paper assumes linear preactivations** (its Definition 1 requires each
`φ` to be a linear map), so this nonlinear example does not contradict the
paper's converse theorems — it only shows that linearity of the layer map is
essential, not merely equivariance.
-/

/-- The pointwise square map on `ℂ`-valued functions is equivariant. -/
theorem pointwise_sq_equivariant :
    Equivariant (G := G) (X := G ⧸ (⊥ : Subgroup G)) (Y := G ⧸ (⊥ : Subgroup G))
      (R := ℂ) (S := ℂ) (fun f => pointwise (fun z : ℂ => z ^ 2) f) :=
  pointwise_equivariant (G := G) (X := G ⧸ (⊥ : Subgroup G)) (fun z : ℂ => z ^ 2)

/-- The pointwise square map is not convolutional: no double-coset kernel `χ`
represents it as a quotient convolution, because quotient convolution is
linear in `f` while squaring is not. -/
theorem pointwise_sq_not_convolutional :
    ¬ ∃ χ : DoubleCoset (⊥ : Subgroup G) (⊥ : Subgroup G) → ℂ,
      ∀ (f : (G ⧸ (⊥ : Subgroup G)) → ℂ) (u : G),
        pointwise (fun z : ℂ => z ^ 2) f (QuotientGroup.mk u) =
          quotientConvolution (⊥ : Subgroup G) (⊥ : Subgroup G) f χ u := by
  rintro ⟨χ, hχ⟩
  let f1 : (G ⧸ (⊥ : Subgroup G)) → ℂ := fun _ => 1
  let f2 : (G ⧸ (⊥ : Subgroup G)) → ℂ := fun _ => 2
  have h1 := hχ f1 (1 : G)
  have h2 := hχ f2 (1 : G)
  have hlin : quotientConvolution (⊥ : Subgroup G) (⊥ : Subgroup G) f2 χ (1 : G) =
      2 * quotientConvolution (⊥ : Subgroup G) (⊥ : Subgroup G) f1 χ (1 : G) := by
    dsimp [quotientConvolution, leftCosetLift, f1, f2]
    simp [Finset.mul_sum]
  dsimp [pointwise, f1] at h1
  dsimp [pointwise, f2] at h2
  rw [hlin] at h2
  rw [← h1] at h2
  norm_num at h2

end PointwiseSquare

end ActivationCounterexamples

end CompactGroupCNN.Finite
