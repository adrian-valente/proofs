module

public import Mathlib
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.RepresentationTheory.Compact.Haar
public import CompactGroupCNN.Core.Basic
public import CompactGroupCNN.Compact.QuotientL2

@[expose] public section

namespace CompactGroupCNN.Homogeneous

open MeasureTheory MulAction
open scoped ENNReal

structure EquivariantMeasurableEquiv (G X Y : Type*) [Group G] [MulAction G X] [MulAction G Y]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) where
  toMeasurableEquiv : X ≃ᵐ Y
  map_smul' : ∀ (g : G) (x : X), toMeasurableEquiv (g • x) = g • toMeasurableEquiv x
  measurePreserving' : MeasurePreserving toMeasurableEquiv μ ν

namespace EquivariantMeasurableEquiv

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y] [MeasurableSpace X]
  [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

theorem map_smul (φ : EquivariantMeasurableEquiv G X Y μ ν) (g : G) (x : X) :
    φ.toMeasurableEquiv (g • x) = g • φ.toMeasurableEquiv x :=
  φ.map_smul' g x

theorem measurePreserving (φ : EquivariantMeasurableEquiv G X Y μ ν) :
    MeasurePreserving φ.toMeasurableEquiv μ ν :=
  φ.measurePreserving'

protected def symm (φ : EquivariantMeasurableEquiv G X Y μ ν) :
    EquivariantMeasurableEquiv G Y X ν μ where
  toMeasurableEquiv := φ.toMeasurableEquiv.symm
  map_smul' g y := by
    apply φ.toMeasurableEquiv.injective
    rw [φ.toMeasurableEquiv.apply_symm_apply, map_smul φ, φ.toMeasurableEquiv.apply_symm_apply]
  measurePreserving' := MeasurePreserving.symm φ.toMeasurableEquiv φ.measurePreserving'

@[simp] theorem symm_toMeasurableEquiv (φ : EquivariantMeasurableEquiv G X Y μ ν) :
    φ.symm.toMeasurableEquiv = φ.toMeasurableEquiv.symm :=
  rfl

theorem symm_map_smul (φ : EquivariantMeasurableEquiv G X Y μ ν) (g : G) (y : Y) :
    φ.toMeasurableEquiv.symm (g • y) = g • φ.toMeasurableEquiv.symm y :=
  φ.symm.map_smul' g y

theorem symm_measurePreserving (φ : EquivariantMeasurableEquiv G X Y μ ν) :
    MeasurePreserving φ.toMeasurableEquiv.symm ν μ :=
  φ.symm.measurePreserving'

@[ext] theorem ext {φ ψ : EquivariantMeasurableEquiv G X Y μ ν}
    (h : φ.toMeasurableEquiv = ψ.toMeasurableEquiv) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

@[simp] theorem symm_symm (φ : EquivariantMeasurableEquiv G X Y μ ν) : φ.symm.symm = φ := by
  ext
  simp

end EquivariantMeasurableEquiv

section lpTranslate

variable {G X E : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]
  [NormedAddCommGroup E] {p : ENNReal} (μ : Measure X) [SMulInvariantMeasure G X μ]

noncomputable def lpTranslate (g : G) : Lp E p μ →+ Lp E p μ :=
  Lp.compMeasurePreserving (fun x : X => g⁻¹ • x) (measurePreserving_smul g⁻¹ μ)

theorem lpTranslate_apply (g : G) (f : Lp E p μ) :
    lpTranslate μ g f =
      Lp.compMeasurePreserving (fun x : X => g⁻¹ • x) (measurePreserving_smul g⁻¹ μ) f :=
  rfl

theorem coeFn_lpTranslate (g : G) (f : Lp E p μ) :
    (↑↑(lpTranslate μ g f) : X → E) =ᵐ[μ] (↑↑f : X → E) ∘ (fun x => g⁻¹ • x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_smul g⁻¹ μ)

theorem coeFn_lpTranslate_eq_inducedAction (g : G) (f : Lp E p μ) :
    (↑↑(lpTranslate μ g f) : X → E) =ᵐ[μ] inducedAction (G := G) g (↑↑f : X → E) :=
  coeFn_lpTranslate μ g f

theorem lpTranslate_one (f : Lp E p μ) : lpTranslate μ (1 : G) f = f := by
  apply Lp.ext
  filter_upwards [coeFn_lpTranslate μ (1 : G) f] with a ha
  rw [ha]
  simp

theorem lpTranslate_mul (g h : G) (f : Lp E p μ) :
    lpTranslate μ (g * h) f = lpTranslate μ g (lpTranslate μ h f) := by
  apply Lp.ext
  have h₁ := coeFn_lpTranslate μ g (lpTranslate μ h f)
  have h₂ := coeFn_lpTranslate μ h f
  have h₂' := (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving.ae_eq_comp h₂
  have h₃ := coeFn_lpTranslate μ (g * h) f
  filter_upwards [h₁, h₂', h₃] with a ha₁ ha₂ ha₃
  rw [ha₁, ha₂, ha₃]
  simp [Function.comp_apply, mul_inv_rev, mul_smul]

end lpTranslate

section quotientComparison

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  (μ : Measure G) [Measure.IsMulLeftInvariant μ] (H : Subgroup G)

open scoped CompactGroupCNN.Compact

theorem lpTranslate_quotientMeasure_eq_lpTranslateQuotient {E : Type*} [NormedAddCommGroup E]
    {p : ENNReal} (g : G) :
    lpTranslate (E := E) (p := p) (CompactGroupCNN.Compact.quotientMeasure μ H) g =
      CompactGroupCNN.Compact.lpTranslateQuotient (E := E) (p := p) μ H g := by
  ext f
  filter_upwards [coeFn_lpTranslate (CompactGroupCNN.Compact.quotientMeasure μ H) g f,
    CompactGroupCNN.Compact.coeFn_lpTranslateQuotient μ H g f] with a ha hb
  rw [ha, hb]

theorem lpTranslate_self_eq_compact_lpTranslate {E : Type*} [NormedAddCommGroup E]
    {p : ENNReal} (g : G) :
    lpTranslate (E := E) (p := p) μ g =
      CompactGroupCNN.Compact.lpTranslate (E := E) (p := p) μ g := by
  ext f
  filter_upwards [coeFn_lpTranslate μ g f,
    CompactGroupCNN.Compact.coeFn_lpTranslate μ g f] with a ha hb
  rw [ha, hb]
  simp [Function.comp_apply, smul_eq_mul]

end quotientComparison

section haarAveraging

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]

theorem smulInvariantMeasure_map_orbit_haarProb (x₀ : X) :
    SMulInvariantMeasure G X (Measure.map (fun g : G => g • x₀) (TauCeti.haarProb G)) :=
  smulInvariantMeasure_map (TauCeti.haarProb G) (fun g : G => g • x₀)
    (fun m a => mul_smul m a x₀) (measurable_smul_const x₀)

theorem eq_map_orbit_haarProb_of_invariant (x₀ : X) [IsPretransitive G X]
    (ν : Measure X) [IsProbabilityMeasure ν] [SMulInvariantMeasure G X ν] :
    ν = Measure.map (fun g : G => g • x₀) (TauCeti.haarProb G) := by
  let haar := TauCeti.haarProb G
  let μ := Measure.map (fun g : G => g • x₀) haar
  ext s hs
  let f : X → ℝ≥0∞ := s.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hs
  have hνs : ∫⁻ x, f x ∂ν = ν s := lintegral_indicator_one hs
  have hμs : ∫⁻ x, f x ∂μ = μ s := lintegral_indicator_one hs
  have h_orbit_meas : Measurable (fun g : G => g • x₀) := measurable_smul_const x₀
  have h_inv (g : G) : ∫⁻ x, f (g • x) ∂ν = ∫⁻ x, f x ∂ν := by
    have hmap : Measure.map (fun x : X => g • x) ν = ν := (measurePreserving_smul g ν).map_eq
    calc
      ∫⁻ x, f (g • x) ∂ν = ∫⁻ y, f y ∂(Measure.map (fun x : X => g • x) ν) :=
        (lintegral_map hf_meas (measurable_const_smul g)).symm
      _ = ∫⁻ y, f y ∂ν := by rw [hmap]
  have h_inner (x : X) : ∫⁻ g : G, f (g • x) ∂haar = μ s := by
    obtain ⟨h, hh⟩ := exists_smul_eq G x₀ x
    calc
      ∫⁻ g : G, f (g • x) ∂haar = ∫⁻ g : G, f ((g * h) • x₀) ∂haar := by
        refine lintegral_congr (fun g => ?_)
        rw [← hh, ← mul_smul]
      _ = ∫⁻ g' : G, f (g' • x₀) ∂(Measure.map (fun g : G => g * h) haar) :=
        (lintegral_map (hf_meas.comp h_orbit_meas) (measurable_mul_const h)).symm
      _ = ∫⁻ g' : G, f (g' • x₀) ∂haar := by rw [map_mul_right_eq_self haar h]
      _ = ∫⁻ y, f y ∂μ := (lintegral_map hf_meas h_orbit_meas).symm
      _ = μ s := hμs
  have hF_meas : AEMeasurable (Function.uncurry (fun (g : G) (x : X) => f (g • x)))
      (haar.prod ν) := by
    have hmeas : Measurable (Function.uncurry (fun (g : G) (x : X) => f (g • x))) :=
      hf_meas.comp measurable_smul
    exact hmeas.aemeasurable
  calc
    ν s = ∫⁻ x, f x ∂ν := hνs.symm
    _ = ∫⁻ _g : G, ∫⁻ x, f x ∂ν ∂haar := by simp [lintegral_const]
    _ = ∫⁻ g : G, ∫⁻ x, f (g • x) ∂ν ∂haar := by
      refine lintegral_congr (fun g => ?_)
      rw [h_inv g]
    _ = ∫⁻ x, ∫⁻ g : G, f (g • x) ∂haar ∂ν := lintegral_lintegral_swap hF_meas
    _ = ∫⁻ _x, μ s ∂ν := by
      refine lintegral_congr (fun x => ?_)
      rw [h_inner x]
    _ = μ s := by simp [lintegral_const]

end haarAveraging

end CompactGroupCNN.Homogeneous
