module

public import Mathlib
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
public import CompactGroupCNN.Core.Basic
public import CompactGroupCNN.Compact.QuotientL2
public import CompactGroupCNN.Compact.Convolution
public import CompactGroupCNN.Compact.QuotientHSConverse
public import CompactGroupCNN.Homogeneous.Lp
public import CompactGroupCNN.Homogeneous.Measure

@[expose] public section

namespace CompactGroupCNN.Homogeneous

open MeasureTheory MulAction TauCeti
open scoped ENNReal CompactGroupCNN.Compact

section lpTransportIntertwine

variable {G X Y E : Type*} [Group G] [MulAction G X] [MulAction G Y]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableConstSMul G X] [MeasurableConstSMul G Y]
  [NormedAddCommGroup E] {p : ℝ≥0∞} {μ : Measure X} {ν : Measure Y}
  [SMulInvariantMeasure G X μ] [SMulInvariantMeasure G Y ν]

theorem lpTransport_lpTranslate (φ : EquivariantMeasurableEquiv G X Y μ ν)
    (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [Fact (1 ≤ p)]
    (g : G) (f : Lp E p ν) :
    lpTransport 𝕜 φ.toMeasurableEquiv φ.measurePreserving (lpTranslate ν g f) =
      lpTranslate μ g (lpTransport 𝕜 φ.toMeasurableEquiv φ.measurePreserving f) := by
  apply Lp.ext
  have hL := lpTransport_coeFn (E := E) (p := p) 𝕜 φ.toMeasurableEquiv φ.measurePreserving
    (lpTranslate ν g f)
  have hL2 := coeFn_lpTranslate ν g f
  have hL2' := φ.measurePreserving.quasiMeasurePreserving.ae_eq_comp hL2
  have hR := coeFn_lpTranslate μ g
    (lpTransport (E := E) (p := p) 𝕜 φ.toMeasurableEquiv φ.measurePreserving f)
  have hR2 := lpTransport_coeFn (E := E) (p := p) 𝕜 φ.toMeasurableEquiv φ.measurePreserving f
  have hR2' := (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving.ae_eq_comp hR2
  filter_upwards [hL, hL2', hR, hR2'] with x hLx hL2x hRx hR2x
  rw [hLx, hL2x, hRx, hR2x]
  simp [Function.comp_apply, φ.map_smul]

end lpTransportIntertwine

section homogeneousHSConverse

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
  [MeasurableSpace Y] [MulAction G Y] [MeasurableConstSMul G Y]

noncomputable section

theorem homogeneous_hs_converse_convolution (H K : Subgroup G)
    (νX : Measure X) [SMulInvariantMeasure G X νX]
    (νY : Measure Y) [SMulInvariantMeasure G Y νY]
    (φ : EquivariantMeasurableEquiv G (G ⧸ H) X
      (CompactGroupCNN.Compact.quotientMeasure (haarProb G) H) νX)
    (ψ : EquivariantMeasurableEquiv G (G ⧸ K) Y
      (CompactGroupCNN.Compact.quotientMeasure (haarProb G) K) νY)
    (T : Lp ℂ 2 νX →L[ℂ] Lp ℂ 2 νY)
    (hHS : schattenGauge 2 T < ∞)
    (hEquiv : ∀ (g : G) (f : Lp ℂ 2 νX),
      T (lpTranslate νX g f) = lpTranslate νY g (T f)) :
    ∃ χ : G → ℂ,
      MemLp χ 2 (haarProb G) ∧
      (∀ h : H, ∀ᵐ w ∂(haarProb G), χ ((h : G) * w) = χ w) ∧
      (∀ k : K, ∀ᵐ w ∂(haarProb G), χ (w * (k : G)) = χ w) ∧
      ∀ f : Lp ℂ 2 νX,
        (fun u : G => (T f : Y → ℂ) (ψ.toMeasurableEquiv (QuotientGroup.mk u))) =ᵐ[haarProb G]
          fun u => CompactGroupCNN.Compact.convolution (haarProb G)
            (fun q => (f : X → ℂ) (φ.toMeasurableEquiv q)) χ u := by
  let U : Lp ℂ 2 νX ≃ₗᵢ[ℂ] Lp ℂ 2 (CompactGroupCNN.Compact.quotientMeasure (haarProb G) H) :=
    lpTransport (E := ℂ) (p := 2) ℂ φ.toMeasurableEquiv φ.measurePreserving
  let V : Lp ℂ 2 νY ≃ₗᵢ[ℂ] Lp ℂ 2 (CompactGroupCNN.Compact.quotientMeasure (haarProb G) K) :=
    lpTransport (E := ℂ) (p := 2) ℂ ψ.toMeasurableEquiv ψ.measurePreserving
  let T' : Lp ℂ 2 (CompactGroupCNN.Compact.quotientMeasure (haarProb G) H) →L[ℂ]
      Lp ℂ 2 (CompactGroupCNN.Compact.quotientMeasure (haarProb G) K) :=
    (V : Lp ℂ 2 νY →L[ℂ] Lp ℂ 2 (CompactGroupCNN.Compact.quotientMeasure (haarProb G) K)) ∘L T ∘L
      (U.symm : Lp ℂ 2 (CompactGroupCNN.Compact.quotientMeasure (haarProb G) H) →L[ℂ] Lp ℂ 2 νX)
  have hT'_def (f' : Lp ℂ 2 (CompactGroupCNN.Compact.quotientMeasure (haarProb G) H)) :
      T' f' = V (T (U.symm f')) :=
    rfl
  have hHS' : schattenGauge 2 T' < ∞ := by
    have h_eq : schattenGauge 2 T' = schattenGauge 2 T :=
      schattenGauge_two_linearIsometryEquiv_comp_comp_symm U V T
    rw [h_eq]
    exact hHS
  have hUsymm_translate (g : G)
      (f' : Lp ℂ 2 (CompactGroupCNN.Compact.quotientMeasure (haarProb G) H)) :
      U.symm (lpTranslate (CompactGroupCNN.Compact.quotientMeasure (haarProb G) H) g f') =
        lpTranslate νX g (U.symm f') := by
    have h := lpTransport_lpTranslate φ.symm (E := ℂ) (p := 2) ℂ g f'
    simpa [U, lpTransport_symm_apply, lpTransport_apply] using h
  have hV_translate (g : G) (f : Lp ℂ 2 νY) :
      V (lpTranslate νY g f) =
        lpTranslate (CompactGroupCNN.Compact.quotientMeasure (haarProb G) K) g (V f) :=
    lpTransport_lpTranslate ψ (E := ℂ) (p := 2) ℂ g f
  have hquotH (g : G) :
      lpTranslate (E := ℂ) (p := 2) (CompactGroupCNN.Compact.quotientMeasure (haarProb G) H) g =
        CompactGroupCNN.Compact.lpTranslateQuotient (E := ℂ) (p := 2) (haarProb G) H g :=
    lpTranslate_quotientMeasure_eq_lpTranslateQuotient (haarProb G) H g
  have hquotK (g : G) :
      lpTranslate (E := ℂ) (p := 2) (CompactGroupCNN.Compact.quotientMeasure (haarProb G) K) g =
        CompactGroupCNN.Compact.lpTranslateQuotient (E := ℂ) (p := 2) (haarProb G) K g :=
    lpTranslate_quotientMeasure_eq_lpTranslateQuotient (haarProb G) K g
  have hEquiv' : ∀ (g : G)
      (f' : Lp ℂ 2 (CompactGroupCNN.Compact.quotientMeasure (haarProb G) H)),
      T' (CompactGroupCNN.Compact.lpTranslateQuotient (haarProb G) H g f') =
        CompactGroupCNN.Compact.lpTranslateQuotient (haarProb G) K g (T' f') := by
    intro g f'
    rw [← hquotH g, ← hquotK g]
    rw [hT'_def, hT'_def]
    rw [hUsymm_translate g f']
    rw [hEquiv g (U.symm f')]
    rw [hV_translate g (T (U.symm f'))]
  rcases CompactGroupCNN.Compact.quotient_hs_converse_convolution H K T' hHS' hEquiv' with
    ⟨χ, hχ_mem, hχ_H, hχ_K, hconv⟩
  refine ⟨χ, hχ_mem, hχ_H, hχ_K, ?_⟩
  intro f
  have hT'Uf : T' (U f) = V (T f) := by
    rw [hT'_def, U.symm_apply_apply]
  have hV_coeFn : (V (T f) : G ⧸ K → ℂ) =ᵐ[CompactGroupCNN.Compact.quotientMeasure (haarProb G) K]
      (T f : Y → ℂ) ∘ ψ.toMeasurableEquiv :=
    lpTransport_coeFn (E := ℂ) (p := 2) ℂ ψ.toMeasurableEquiv ψ.measurePreserving (T f)
  have hπK_mp := CompactGroupCNN.Compact.measurePreserving_quotientMk (haarProb G) K
  have hV_pull : ((V (T f) : G ⧸ K → ℂ) ∘ (QuotientGroup.mk : G → G ⧸ K)) =ᵐ[haarProb G]
      ((T f : Y → ℂ) ∘ ψ.toMeasurableEquiv) ∘ (QuotientGroup.mk : G → G ⧸ K) :=
    hπK_mp.quasiMeasurePreserving.ae_eq_comp hV_coeFn
  have hLHS_eq : (fun u : G => (T f : Y → ℂ) (ψ.toMeasurableEquiv (QuotientGroup.mk u))) =ᵐ[haarProb G]
      ((V (T f) : G ⧸ K → ℂ) ∘ (QuotientGroup.mk : G → G ⧸ K)) := by
    simpa [Function.comp_def] using hV_pull.symm
  have hconvUf := hconv (U f)
  rw [hT'Uf] at hconvUf
  have hU_coeFn : (U f : G ⧸ H → ℂ) =ᵐ[CompactGroupCNN.Compact.quotientMeasure (haarProb G) H]
      (f : X → ℂ) ∘ φ.toMeasurableEquiv :=
    lpTransport_coeFn (E := ℂ) (p := 2) ℂ φ.toMeasurableEquiv φ.measurePreserving f
  have hΦ_mp (u : G) : MeasurePreserving
      (fun v : G => (QuotientGroup.mk : G → G ⧸ H) (u * v⁻¹))
      (haarProb G) (CompactGroupCNN.Compact.quotientMeasure (haarProb G) H) := by
    have h_eq : (fun v : G => (QuotientGroup.mk : G → G ⧸ H) (u * v⁻¹)) =
        (fun q : G ⧸ H => u • q) ∘ (QuotientGroup.mk : G → G ⧸ H) ∘ (fun v : G => v⁻¹) := by
      funext v
      simp [MulAction.Quotient.smul_mk]
    rw [h_eq]
    exact (CompactGroupCNN.Compact.measurePreserving_smul_quotientMeasure (haarProb G) H u).comp
      ((CompactGroupCNN.Compact.measurePreserving_quotientMk (haarProb G) H).comp
        (Measure.measurePreserving_inv (haarProb G)))
  have hconv_eq (u : G) :
      CompactGroupCNN.Compact.convolution (haarProb G) (U f : G ⧸ H → ℂ) χ u =
        CompactGroupCNN.Compact.convolution (haarProb G)
          (fun q => (f : X → ℂ) (φ.toMeasurableEquiv q)) χ u := by
    unfold CompactGroupCNN.Compact.convolution
    apply integral_congr_ae
    have h_pull := (hΦ_mp u).quasiMeasurePreserving.ae_eq_comp hU_coeFn
    filter_upwards [h_pull] with v hv
    simp only [Function.comp_apply] at hv
    rw [hv]
  have hRHS_eq : (fun u => CompactGroupCNN.Compact.convolution (haarProb G)
      (U f : G ⧸ H → ℂ) χ u) =ᵐ[haarProb G]
      (fun u => CompactGroupCNN.Compact.convolution (haarProb G)
        (fun q => (f : X → ℂ) (φ.toMeasurableEquiv q)) χ u) := by
    filter_upwards [] with u
    rw [hconv_eq u]
  exact hLHS_eq.trans (hconvUf.trans hRHS_eq)

end

end homogeneousHSConverse

end CompactGroupCNN.Homogeneous
