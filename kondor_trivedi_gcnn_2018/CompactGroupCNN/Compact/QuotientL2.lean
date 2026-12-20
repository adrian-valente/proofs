module

public import Mathlib
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.RepresentationTheory.Compact.Haar
public import CompactGroupCNN.Core.Basic

/-!
# Quotient measures and the L² pullback for closed subgroups

Let `G` be a group with a measurable space and `H ≤ G` a subgroup, so `G ⧸ H` carries the
coinduced (quotient) measurable space. This file builds the measure-theoretic infrastructure for
passing between functions on `G` and functions on the coset space `G ⧸ H`:

* `quotientMeasure μ H`: the pushforward of a measure `μ` on `G` along the quotient map
  `QuotientGroup.mk : G → G ⧸ H`, with its measurability, measure-preserving, probability /
  finite-measure, and left-`G`-invariance properties.
* `quotientL2Pullback μ H`: the `ℂ`-linear isometry `L²(G ⧸ H, quotientMeasure μ H) → L²(G, μ)`
  given on representatives by precomposition with `QuotientGroup.mk`, with `coeFn` and norm
  lemmas.
* `lpTranslate` / `lpTranslateQuotient` and `quotientL2Pullback_translate`: left-translation
  operators on the two `L²` spaces (matching `inducedAction` on representatives) and the proof
  that the pullback intertwines them.

Everything is generic over the measure `μ`; the final section specializes to the normalized Haar
probability measure `TauCeti.haarProb G` of a compact group. The two `scoped` instances
(`measurableConstSMul_quotient`, `smulInvariantMeasure_quotientMeasureInst`) are available after
`open scoped CompactGroupCNN.Compact`.
-/

@[expose] public section

namespace CompactGroupCNN.Compact

open MeasureTheory

variable {G : Type*} [Group G] [MeasurableSpace G]

/-! ## Quotient measure -/

/-- The pushforward of `μ` along the quotient map `G → G ⧸ H`, where `G ⧸ H` carries the
coinduced (quotient) measurable space. -/
noncomputable def quotientMeasure (μ : Measure G) (H : Subgroup G) : Measure (G ⧸ H) :=
  Measure.map (QuotientGroup.mk : G → G ⧸ H) μ

theorem measurable_quotientMk (H : Subgroup G) : Measurable (QuotientGroup.mk : G → G ⧸ H) :=
  QuotientGroup.measurable_coe

theorem measurePreserving_quotientMk (μ : Measure G) (H : Subgroup G) :
    MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) μ (quotientMeasure μ H) :=
  (measurable_quotientMk H).measurePreserving μ

@[simp] theorem quotientMeasure_apply (μ : Measure G) (H : Subgroup G) {s : Set (G ⧸ H)}
    (hs : MeasurableSet s) : quotientMeasure μ H s = μ (QuotientGroup.mk ⁻¹' s) :=
  Measure.map_apply (measurable_quotientMk H) hs

instance (μ : Measure G) [IsProbabilityMeasure μ] (H : Subgroup G) :
    IsProbabilityMeasure (quotientMeasure μ H) := by
  unfold quotientMeasure; infer_instance

instance (μ : Measure G) [IsFiniteMeasure μ] (H : Subgroup G) :
    IsFiniteMeasure (quotientMeasure μ H) := by
  unfold quotientMeasure; infer_instance

/-! ## Invariance under the left `G`-action -/

section invariance

variable [MeasurableMul G]

theorem measurable_const_smul_quotientMk (H : Subgroup G) (g : G) :
    Measurable (fun x : G ⧸ H => g • x) := by
  rw [QuotientGroup.measurable_from_quotient]
  have h : (fun x : G ⧸ H => g • x) ∘ (QuotientGroup.mk : G → G ⧸ H) =
      (QuotientGroup.mk : G → G ⧸ H) ∘ (fun x : G => g * x) := by
    funext x; simp [MulAction.Quotient.smul_mk]
  rw [h]
  exact (measurable_quotientMk H).comp (measurable_const_mul g)

scoped instance measurableConstSMul_quotient (H : Subgroup G) : MeasurableConstSMul G (G ⧸ H) :=
  ⟨measurable_const_smul_quotientMk H⟩

theorem smulInvariantMeasure_quotientMeasure (μ : Measure G) [Measure.IsMulLeftInvariant μ]
    (H : Subgroup G) : SMulInvariantMeasure G (G ⧸ H) (quotientMeasure μ H) := by
  refine ⟨fun g s hs => ?_⟩
  have hs' : MeasurableSet ((fun x : G ⧸ H => g • x) ⁻¹' s) :=
    measurable_const_smul_quotientMk H g hs
  rw [quotientMeasure_apply μ H hs', quotientMeasure_apply μ H hs]
  have hpre : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((fun x : G ⧸ H => g • x) ⁻¹' s) =
      (fun x : G => g * x) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' s) := by
    ext x; simp [MulAction.Quotient.smul_mk]
  rw [hpre]
  exact measure_preimage_mul μ g _

scoped instance smulInvariantMeasure_quotientMeasureInst (μ : Measure G)
    [Measure.IsMulLeftInvariant μ] (H : Subgroup G) :
    SMulInvariantMeasure G (G ⧸ H) (quotientMeasure μ H) :=
  smulInvariantMeasure_quotientMeasure μ H

theorem measurePreserving_smul_quotientMeasure (μ : Measure G) [Measure.IsMulLeftInvariant μ]
    (H : Subgroup G) (g : G) :
    MeasurePreserving (fun x : G ⧸ H => g • x) (quotientMeasure μ H) (quotientMeasure μ H) := by
  refine ⟨measurable_const_smul_quotientMk H g, ?_⟩
  rw [quotientMeasure,
    Measure.map_map (measurable_const_smul_quotientMk H g) (measurable_quotientMk H)]
  have hcomp : (fun x : G ⧸ H => g • x) ∘ (QuotientGroup.mk : G → G ⧸ H) =
      (QuotientGroup.mk : G → G ⧸ H) ∘ (fun x : G => g * x) := by
    funext x; simp [MulAction.Quotient.smul_mk]
  rw [hcomp, ← Measure.map_map (measurable_quotientMk H) (measurable_const_mul g)]
  exact congrArg (Measure.map (QuotientGroup.mk : G → G ⧸ H))
    (MeasureTheory.map_mul_left_eq_self μ g)

end invariance

/-! ## L² pullback isometry -/

noncomputable section

/-- The L² pullback along the quotient map `G → G ⧸ H`, as a `ℂ`-linear isometry from
`L²(G ⧸ H, quotientMeasure μ H)` into `L²(G, μ)`. On representatives it is precomposition
with `QuotientGroup.mk`. -/
noncomputable def quotientL2Pullback (μ : Measure G) (H : Subgroup G) :
    Lp ℂ 2 (quotientMeasure μ H) →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (QuotientGroup.mk : G → G ⧸ H) (measurePreserving_quotientMk μ H)

theorem quotientL2Pullback_apply (μ : Measure G) (H : Subgroup G)
    (f : Lp ℂ 2 (quotientMeasure μ H)) :
    quotientL2Pullback μ H f =
      Lp.compMeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (measurePreserving_quotientMk μ H) f :=
  rfl

theorem coeFn_quotientL2Pullback (μ : Measure G) (H : Subgroup G)
    (f : Lp ℂ 2 (quotientMeasure μ H)) :
    (↑↑(quotientL2Pullback μ H f) : G → ℂ) =ᵐ[μ]
      (↑↑f : G ⧸ H → ℂ) ∘ (QuotientGroup.mk : G → G ⧸ H) := by
  rw [quotientL2Pullback_apply]
  exact Lp.coeFn_compMeasurePreserving f (measurePreserving_quotientMk μ H)

@[simp] theorem norm_quotientL2Pullback (μ : Measure G) (H : Subgroup G)
    (f : Lp ℂ 2 (quotientMeasure μ H)) : ‖quotientL2Pullback μ H f‖ = ‖f‖ := by
  rw [quotientL2Pullback_apply]
  exact Lp.norm_compMeasurePreserving f (measurePreserving_quotientMk μ H)

theorem isometry_quotientL2Pullback (μ : Measure G) (H : Subgroup G) :
    Isometry (quotientL2Pullback μ H) :=
  (quotientL2Pullback μ H).isometry

/-! ## Translation compatibility -/

section translation

variable [MeasurableMul G]

/-- Left translation by `g` on `L^p(G, μ)`; on representatives this sends `f` to
`fun a => f (g⁻¹ * a)`, matching `inducedAction g`. -/
noncomputable def lpTranslate {E : Type*} [NormedAddCommGroup E] {p : ENNReal}
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] (g : G) : Lp E p μ →+ Lp E p μ :=
  Lp.compMeasurePreserving (fun a : G => g⁻¹ * a) (measurePreserving_mul_left μ g⁻¹)

/-- Left translation by `g` on `L^p(G ⧸ H, quotientMeasure μ H)`; on representatives this
sends `f` to `fun x => f (g⁻¹ • x)`, matching `inducedAction g`. -/
noncomputable def lpTranslateQuotient {E : Type*} [NormedAddCommGroup E] {p : ENNReal}
    (μ : Measure G) (H : Subgroup G) [Measure.IsMulLeftInvariant μ] (g : G) :
    Lp E p (quotientMeasure μ H) →+ Lp E p (quotientMeasure μ H) :=
  Lp.compMeasurePreserving (fun x : G ⧸ H => g⁻¹ • x)
    (measurePreserving_smul_quotientMeasure μ H g⁻¹)

variable (μ : Measure G) (H : Subgroup G) [Measure.IsMulLeftInvariant μ]

theorem lpTranslate_apply {E : Type*} [NormedAddCommGroup E] {p : ENNReal} (g : G)
    (f : Lp E p μ) :
    lpTranslate μ g f =
      Lp.compMeasurePreserving (fun a : G => g⁻¹ * a) (measurePreserving_mul_left μ g⁻¹) f :=
  rfl

theorem lpTranslateQuotient_apply {E : Type*} [NormedAddCommGroup E] {p : ENNReal} (g : G)
    (f : Lp E p (quotientMeasure μ H)) :
    lpTranslateQuotient μ H g f =
      Lp.compMeasurePreserving (fun x : G ⧸ H => g⁻¹ • x)
        (measurePreserving_smul_quotientMeasure μ H g⁻¹) f :=
  rfl

theorem coeFn_lpTranslate {E : Type*} [NormedAddCommGroup E] {p : ENNReal} (g : G)
    (f : Lp E p μ) :
    (↑↑(lpTranslate μ g f) : G → E) =ᵐ[μ] (↑↑f : G → E) ∘ (fun a => g⁻¹ * a) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ g⁻¹)

theorem coeFn_lpTranslateQuotient {E : Type*} [NormedAddCommGroup E] {p : ENNReal} (g : G)
    (f : Lp E p (quotientMeasure μ H)) :
    (↑↑(lpTranslateQuotient μ H g f) : G ⧸ H → E) =ᵐ[quotientMeasure μ H]
      (↑↑f : G ⧸ H → E) ∘ (fun x => g⁻¹ • x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_smul_quotientMeasure μ H g⁻¹)

/-- `lpTranslate` agrees with the project's `inducedAction` on representatives. -/
theorem coeFn_lpTranslate_eq_inducedAction {E : Type*} [NormedAddCommGroup E] {p : ENNReal}
    (g : G) (f : Lp E p μ) :
    (↑↑(lpTranslate μ g f) : G → E) =ᵐ[μ] inducedAction (G := G) g (↑↑f : G → E) :=
  coeFn_lpTranslate μ g f

/-- `lpTranslateQuotient` agrees with the project's `inducedAction` on representatives. -/
theorem coeFn_lpTranslateQuotient_eq_inducedAction {E : Type*} [NormedAddCommGroup E] {p : ENNReal}
    (g : G) (f : Lp E p (quotientMeasure μ H)) :
    (↑↑(lpTranslateQuotient μ H g f) : G ⧸ H → E) =ᵐ[quotientMeasure μ H]
      inducedAction (G := G) g (↑↑f : G ⧸ H → E) :=
  coeFn_lpTranslateQuotient μ H g f

/-- The L² pullback commutes with left translation: pulling back a translated function equals
translating the pullback. -/
theorem quotientL2Pullback_translate (g : G) (f : Lp ℂ 2 (quotientMeasure μ H)) :
    quotientL2Pullback μ H (lpTranslateQuotient μ H g f) =
      lpTranslate μ g (quotientL2Pullback μ H f) := by
  apply Lp.ext
  simp only [quotientL2Pullback_apply, lpTranslate_apply, lpTranslateQuotient_apply]
  set hmk := measurePreserving_quotientMk μ H
  set hquot := measurePreserving_smul_quotientMeasure μ H g⁻¹
  set hG := measurePreserving_mul_left μ g⁻¹
  have hL := Lp.coeFn_compMeasurePreserving
    (Lp.compMeasurePreserving (fun x : G ⧸ H => g⁻¹ • x) hquot f) hmk
  have hL2 := Lp.coeFn_compMeasurePreserving f hquot
  have hR := Lp.coeFn_compMeasurePreserving
    (Lp.compMeasurePreserving (QuotientGroup.mk : G → G ⧸ H) hmk f) hG
  have hR2 := Lp.coeFn_compMeasurePreserving f hmk
  have hR2' : ((↑↑(Lp.compMeasurePreserving (QuotientGroup.mk : G → G ⧸ H) hmk f) : G → ℂ) ∘
      (fun a : G => g⁻¹ * a)) =ᵐ[μ]
      (((↑↑f : G ⧸ H → ℂ) ∘ (QuotientGroup.mk : G → G ⧸ H)) ∘ (fun a : G => g⁻¹ * a)) :=
    hG.quasiMeasurePreserving.ae_eq_comp hR2
  have hmid : (((↑↑f : G ⧸ H → ℂ) ∘ (fun x : G ⧸ H => g⁻¹ • x)) ∘
      (QuotientGroup.mk : G → G ⧸ H)) =
      (((↑↑f : G ⧸ H → ℂ) ∘ (QuotientGroup.mk : G → G ⧸ H)) ∘ (fun a : G => g⁻¹ * a)) := by
    funext a; simp [Function.comp_apply, MulAction.Quotient.smul_mk]
  have hL2' : ((↑↑(Lp.compMeasurePreserving (fun x : G ⧸ H => g⁻¹ • x) hquot f) : G ⧸ H → ℂ) ∘
      (QuotientGroup.mk : G → G ⧸ H)) =ᵐ[μ]
      (((↑↑f : G ⧸ H → ℂ) ∘ (fun x : G ⧸ H => g⁻¹ • x)) ∘ (QuotientGroup.mk : G → G ⧸ H)) :=
    hmk.quasiMeasurePreserving.ae_eq_comp hL2
  filter_upwards [hL, hL2', hR, hR2'] with a haL haL2 haR haR2
  rw [haL, haL2, haR, haR2]
  exact congrFun hmid a

end translation

/-! ## Specialization to normalized Haar measure -/

section haarProb

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- For a compact group, the quotient of the normalized Haar measure `TauCeti.haarProb G` is a
probability measure on `G ⧸ H`. -/
theorem isProbabilityMeasure_quotientHaarProb (H : Subgroup G) :
    IsProbabilityMeasure (quotientMeasure (TauCeti.haarProb G) H) := by
  infer_instance

/-- The quotient of `TauCeti.haarProb G` is σ-finite (indeed finite). -/
theorem sigmaFinite_quotientHaarProb (H : Subgroup G) :
    SigmaFinite (quotientMeasure (TauCeti.haarProb G) H) := by
  infer_instance

/-- The quotient of `TauCeti.haarProb G` is invariant under the left `G`-action on `G ⧸ H`. -/
theorem smulInvariantMeasure_quotientHaarProb (H : Subgroup G) [MeasurableMul G] :
    SMulInvariantMeasure G (G ⧸ H) (quotientMeasure (TauCeti.haarProb G) H) :=
  smulInvariantMeasure_quotientMeasure (TauCeti.haarProb G) H

/-- The L² pullback for the normalized Haar measure. -/
noncomputable def haarQuotientL2Pullback (H : Subgroup G) :
    Lp ℂ 2 (quotientMeasure (TauCeti.haarProb G) H) →ₗᵢ[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
  quotientL2Pullback (TauCeti.haarProb G) H

end haarProb

end

end CompactGroupCNN.Compact
