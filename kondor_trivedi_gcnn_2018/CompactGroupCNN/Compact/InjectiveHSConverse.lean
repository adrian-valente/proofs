module

public import CompactGroupCNN.Compact.QuotientHSConverse

@[expose] public section

open MeasureTheory TauCeti
open scoped ENNReal CompactGroupCNN.Compact
namespace CompactGroupCNN.Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableMul₂ G] [MeasurableInv G]

noncomputable section

/-!
# Injective pointwise activations for the compact HS converse

The full-layer map `A` is assumed to land in `L²` and to agree almost everywhere with
`σ (T f)`.  Its equivariance is assumed as an equality of `L²` classes.  Injectivity of `σ`
then cancels the activation almost everywhere, reducing the full-layer statement to the
linear quotient HS converse.  No linearity or measurability of `σ` is needed beyond these
hypotheses.
-/

theorem quotient_hs_injectiveActivation_converse (H K : Subgroup G)
    (T : Lp ℂ 2 (quotientMeasure (haarProb G) H) →L[ℂ] Lp ℂ 2 (quotientMeasure (haarProb G) K))
    (A : Lp ℂ 2 (quotientMeasure (haarProb G) H) → Lp ℂ 2 (quotientMeasure (haarProb G) K))
    (σ : ℂ → ℂ) (hσ : Function.Injective σ)
    (hHS : schattenGauge 2 T < ∞)
    (hA : ∀ f, (A f : G ⧸ K → ℂ) =ᵐ[quotientMeasure (haarProb G) K]
      fun x => σ ((T f : G ⧸ K → ℂ) x))
    (hAEquiv : ∀ (g : G) (f : Lp ℂ 2 (quotientMeasure (haarProb G) H)),
      A (lpTranslateQuotient (haarProb G) H g f) =
        lpTranslateQuotient (haarProb G) K g (A f)) :
    ∃ χ : G → ℂ,
      MemLp χ 2 (haarProb G) ∧
      (∀ h : H, ∀ᵐ w ∂(haarProb G), χ ((h : G) * w) = χ w) ∧
      (∀ k : K, ∀ᵐ w ∂(haarProb G), χ (w * (k : G)) = χ w) ∧
      ∀ f : Lp ℂ 2 (quotientMeasure (haarProb G) H),
        ((A f : G ⧸ K → ℂ) ∘ (QuotientGroup.mk : G → G ⧸ K)) =ᵐ[haarProb G]
          fun u => σ (convolution (haarProb G) (f : G ⧸ H → ℂ) χ u) := by
  have hEquiv : ∀ (g : G) (f : Lp ℂ 2 (quotientMeasure (haarProb G) H)),
      T (lpTranslateQuotient (haarProb G) H g f) =
        lpTranslateQuotient (haarProb G) K g (T f) := by
    intro g f
    apply Lp.ext
    have hA_trans := hA (lpTranslateQuotient (haarProb G) H g f)
    have hA_f := hA f
    have hAE_ae : (A (lpTranslateQuotient (haarProb G) H g f) : G ⧸ K → ℂ) =ᵐ[
        quotientMeasure (haarProb G) K]
        (lpTranslateQuotient (haarProb G) K g (A f) : G ⧸ K → ℂ) :=
      Lp.ext_iff.mp (hAEquiv g f)
    have hTransA : (lpTranslateQuotient (haarProb G) K g (A f) : G ⧸ K → ℂ) =ᵐ[
        quotientMeasure (haarProb G) K]
        (A f : G ⧸ K → ℂ) ∘ (fun x => g⁻¹ • x) :=
      coeFn_lpTranslateQuotient (haarProb G) K g (A f)
    have hTransT : (lpTranslateQuotient (haarProb G) K g (T f) : G ⧸ K → ℂ) =ᵐ[
        quotientMeasure (haarProb G) K]
        (T f : G ⧸ K → ℂ) ∘ (fun x => g⁻¹ • x) :=
      coeFn_lpTranslateQuotient (haarProb G) K g (T f)
    have hmp : MeasurePreserving (fun x : G ⧸ K => g⁻¹ • x)
        (quotientMeasure (haarProb G) K) (quotientMeasure (haarProb G) K) :=
      measurePreserving_smul_quotientMeasure (haarProb G) K g⁻¹
    have hA_f_pull := hmp.quasiMeasurePreserving.ae_eq_comp hA_f
    have h_right : (fun x => σ ((T f : G ⧸ K → ℂ) (g⁻¹ • x))) =ᵐ[
        quotientMeasure (haarProb G) K]
        (fun x => σ ((lpTranslateQuotient (haarProb G) K g (T f) : G ⧸ K → ℂ) x)) := by
      filter_upwards [hTransT.symm] with x hx
      exact congrArg σ hx
    have hsigma : (fun x => σ ((T (lpTranslateQuotient (haarProb G) H g f) : G ⧸ K → ℂ) x)) =ᵐ[
        quotientMeasure (haarProb G) K]
        (fun x => σ ((lpTranslateQuotient (haarProb G) K g (T f) : G ⧸ K → ℂ) x)) := by
      refine (hA_trans.symm.trans hAE_ae).trans (hTransA.trans (hA_f_pull.trans ?_))
      simpa [Function.comp_def] using h_right
    filter_upwards [hsigma] with x hx
    exact hσ hx
  rcases quotient_hs_converse_convolution H K T hHS hEquiv with
    ⟨χ, hχ_mem, hχ_H, hχ_K, hconv⟩
  refine ⟨χ, hχ_mem, hχ_H, hχ_K, ?_⟩
  intro f
  have hA_f := hA f
  have hπK_mp := measurePreserving_quotientMk (haarProb G) K
  have hA_f_pull := hπK_mp.quasiMeasurePreserving.ae_eq_comp hA_f
  have hsigma_conv : (fun x => σ ((T f : G ⧸ K → ℂ) x)) ∘
      (QuotientGroup.mk : G → G ⧸ K) =ᵐ[haarProb G]
      fun u => σ (convolution (haarProb G) (f : G ⧸ H → ℂ) χ u) := by
    filter_upwards [hconv f] with u hu
    exact congrArg σ hu
  exact hA_f_pull.trans hsigma_conv

end

end CompactGroupCNN.Compact
