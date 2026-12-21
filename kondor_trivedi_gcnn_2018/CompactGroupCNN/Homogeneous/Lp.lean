module

public import Mathlib
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance

@[expose] public section

namespace CompactGroupCNN.Homogeneous

open MeasureTheory
open scoped ENNReal NNReal InnerProduct

section LpTransport

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {E : Type*} [NormedAddCommGroup E]
  {p : ℝ≥0∞}

variable (e : α ≃ᵐ β) (hmp : MeasurePreserving e μ ν)

theorem compMeasurePreserving_comp_symm (f : Lp E p μ) :
    Lp.compMeasurePreserving e hmp
      (Lp.compMeasurePreserving e.symm (MeasurePreserving.symm e hmp) f) = f := by
  apply Lp.ext
  have h1 : Lp.compMeasurePreserving e hmp
      (Lp.compMeasurePreserving e.symm (MeasurePreserving.symm e hmp) f) =ᵐ[μ]
      (Lp.compMeasurePreserving e.symm (MeasurePreserving.symm e hmp) f) ∘ e :=
    Lp.coeFn_compMeasurePreserving _ hmp
  have h2 : Lp.compMeasurePreserving e.symm (MeasurePreserving.symm e hmp) f =ᵐ[ν]
      f ∘ e.symm :=
    Lp.coeFn_compMeasurePreserving f (MeasurePreserving.symm e hmp)
  have h2' : (Lp.compMeasurePreserving e.symm (MeasurePreserving.symm e hmp) f) ∘ e =ᵐ[μ]
      (f ∘ e.symm) ∘ e :=
    hmp.quasiMeasurePreserving.ae_eq_comp h2
  have h3 : (f ∘ e.symm) ∘ e =ᵐ[μ] f := by
    filter_upwards with x
    simp
  exact h1.trans (h2'.trans h3)

theorem compMeasurePreserving_symm_comp (f : Lp E p ν) :
    Lp.compMeasurePreserving e.symm (MeasurePreserving.symm e hmp)
      (Lp.compMeasurePreserving e hmp f) = f :=
  compMeasurePreserving_comp_symm e.symm (MeasurePreserving.symm e hmp) f

end LpTransport

section LpTransportEquiv

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {E : Type*} [NormedAddCommGroup E]
  {p : ℝ≥0∞}

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [Fact (1 ≤ p)] (e : α ≃ᵐ β) (hmp : MeasurePreserving e μ ν)

noncomputable def lpTransport : Lp E p ν ≃ₗᵢ[𝕜] Lp E p μ :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ (E := E) (p := p) 𝕜 e hmp) (by
      intro g
      refine ⟨Lp.compMeasurePreservingₗᵢ 𝕜 e.symm (MeasurePreserving.symm e hmp) g, ?_⟩
      exact compMeasurePreserving_comp_symm e hmp g)

@[simp] theorem lpTransport_apply (f : Lp E p ν) :
    lpTransport 𝕜 e hmp f = Lp.compMeasurePreserving e hmp f :=
  rfl

theorem lpTransport_coeFn (f : Lp E p ν) :
    lpTransport 𝕜 e hmp f =ᵐ[μ] f ∘ e :=
  Lp.coeFn_compMeasurePreserving f hmp

@[simp] theorem lpTransport_symm_apply (f : Lp E p μ) :
    (lpTransport 𝕜 e hmp).symm f =
      Lp.compMeasurePreserving e.symm (MeasurePreserving.symm e hmp) f := by
  apply (lpTransport 𝕜 e hmp).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (compMeasurePreserving_comp_symm e hmp f).symm

theorem lpTransport_symm_coeFn (f : Lp E p μ) :
    (lpTransport 𝕜 e hmp).symm f =ᵐ[ν] f ∘ e.symm := by
  rw [lpTransport_symm_apply]
  exact Lp.coeFn_compMeasurePreserving f (MeasurePreserving.symm e hmp)

@[simp] theorem lpTransport_norm (f : Lp E p ν) :
    ‖lpTransport 𝕜 e hmp f‖ = ‖f‖ :=
  (lpTransport 𝕜 e hmp).norm_map f

end LpTransportEquiv

section SchattenGauge

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F E' F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']

theorem schattenGauge_linearIsometryEquiv_comp_comp_symm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (U : E ≃ₗᵢ[𝕜] E') (V : F ≃ₗᵢ[𝕜] F') (T : E →L[𝕜] F) :
    TauCeti.schattenGauge p ((V : F →L[𝕜] F') ∘L T ∘L (U.symm : E' →L[𝕜] E)) =
    TauCeti.schattenGauge p T := by
  have h := TauCeti.schattenGauge_linearIsometry_comp_comp_adjoint p
    (U := V.toLinearIsometry) (X := T) (W := U.toLinearIsometry)
  have hV : V.toLinearIsometry.toContinuousLinearMap = (V : F →L[𝕜] F') :=
    LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry _
  have hU : U.toLinearIsometry.toContinuousLinearMap = (U : E →L[𝕜] E') :=
    LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry _
  simpa [hV, hU, LinearIsometryEquiv.adjoint_eq_symm] using h

theorem schattenGauge_two_linearIsometryEquiv_comp_comp_symm
    (U : E ≃ₗᵢ[𝕜] E') (V : F ≃ₗᵢ[𝕜] F') (T : E →L[𝕜] F) :
    TauCeti.schattenGauge 2 ((V : F →L[𝕜] F') ∘L T ∘L (U.symm : E' →L[𝕜] E)) =
    TauCeti.schattenGauge 2 T :=
  schattenGauge_linearIsometryEquiv_comp_comp_symm 2 U V T

end SchattenGauge

end CompactGroupCNN.Homogeneous
