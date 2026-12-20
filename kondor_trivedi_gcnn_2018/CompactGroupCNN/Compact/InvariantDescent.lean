module

public import Mathlib
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Invariant Lᵖ descent via Haar averaging

Let `G` be a compact group with normalized Haar measure `TauCeti.haarProb G` acting
measure-preservingly on `(Ω, P)`.  An `f : Lp E p P` that is invariant under the action
(`f (g • x) = f x` for a.e. `x`, for every `g`) descends to the quotient: if `q : Ω → Y` is a
measurable quotient map with a measurable section `s` whose orbits cover `Ω`, then there is a
strongly measurable `χ : Y → E` with `MemLp χ p (P.map q)` and `f =ᵐ[P] χ ∘ q`.

The proof averages a strongly measurable representative `F` of `f` over the group,
`avg x = ∫ g, F (g⁻¹ • x) ∂haarProb G`.  The average is strongly measurable (Fubini-type
measurability of the Bochner integral), pointwise invariant (left invariance of Haar measure),
and agrees with `f` a.e. (the Lᵖ-valued curve `g ↦ f ∘ (g⁻¹ • ·)` is constant by the invariance
hypothesis, and `MeasureTheory.Integrable.coeFn_integral_Lp` identifies its Bochner integral with
the samplewise integral).  Since every `x` lies in the orbit of `s (q x)`, the average is constant
on the fibres of `q`, so `χ = avg ∘ s` satisfies `χ ∘ q = avg` pointwise.
-/

@[expose] public section

namespace CompactGroupCNN.Compact

open MeasureTheory
open scoped ENNReal

/-- The Haar average of `F : Ω → E` over the orbit of `x`,
`∫ g, F (g⁻¹ • x) ∂TauCeti.haarProb G`. -/
noncomputable def haarAvg (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Ω : Type*} [MeasurableSpace Ω] [MulAction G Ω]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Ω → E) (x : Ω) : E :=
  ∫ g : G, F (g⁻¹ • x) ∂TauCeti.haarProb G

variable {G Ω Y E : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [MeasurableInv G]
  [MeasurableSpace Ω] [MulAction G Ω] [MeasurableSMul₂ G Ω]
  [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [MeasurableMul G] [CompleteSpace E] in
/-- The Haar average of a strongly measurable function is strongly measurable. -/
theorem stronglyMeasurable_haarAvg {F : Ω → E} (hF : StronglyMeasurable F) :
    StronglyMeasurable (haarAvg G F) := by
  have hφ_meas : Measurable (fun p : Ω × G => p.2⁻¹ • p.1) := by
    have h₁ : Measurable (fun p : Ω × G => (p.2⁻¹, p.1)) :=
      measurable_snd.inv.prodMk measurable_fst
    exact measurable_smul.comp h₁
  have h_uncurry : StronglyMeasurable (Function.uncurry (fun (x : Ω) (g : G) => F (g⁻¹ • x))) :=
    hF.comp_measurable hφ_meas
  unfold haarAvg
  exact h_uncurry.integral_prod_right (ν := TauCeti.haarProb G)

omit [MeasurableInv G] [MeasurableSMul₂ G Ω] [CompleteSpace E] in
/-- The Haar average is pointwise invariant under the action: left invariance of the normalized
Haar measure makes the average over the orbit of `h • x` agree with the average over the orbit
of `x`. -/
theorem haarAvg_smul (F : Ω → E) (h : G) (x : Ω) : haarAvg G F (h • x) = haarAvg G F x := by
  unfold haarAvg
  calc
    ∫ g : G, F (g⁻¹ • (h • x)) ∂TauCeti.haarProb G
        = ∫ g : G, F ((g⁻¹ * h) • x) ∂TauCeti.haarProb G := by
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      simp only [mul_smul]
    _ = ∫ g : G, F (((h⁻¹ * g)⁻¹) • x) ∂TauCeti.haarProb G := by
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      simp only [mul_inv_rev, inv_inv]
    _ = ∫ g : G, (fun g' : G => F (g'⁻¹ • x)) (h⁻¹ * g) ∂TauCeti.haarProb G := rfl
    _ = ∫ g : G, F (g⁻¹ • x) ∂TauCeti.haarProb G :=
      integral_mul_left_eq_self (fun g' : G => F (g'⁻¹ • x)) h⁻¹

omit [MeasurableMul G] in
/-- An invariant `f : Lp E p P` agrees a.e. with the Haar average of its strongly measurable
representative.  The Lᵖ-valued curve `g ↦ f ∘ (g⁻¹ • ·)` is constant by the invariance
hypothesis, so its Bochner integral over the probability measure `haarProb G` is `f` itself;
`MeasureTheory.Integrable.coeFn_integral_Lp` identifies this integral with the samplewise
integral, which is exactly the Haar average. -/
theorem ae_eq_haarAvg_mk {P : Measure Ω} [SFinite P]
    (hμ : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) P P)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp E p P)
    (hf_inv : ∀ g : G, (fun x => (f : Ω → E) (g • x)) =ᵐ[P] (f : Ω → E)) :
    (f : Ω → E) =ᵐ[P] haarAvg G ((Lp.aestronglyMeasurable f).mk f) := by
  set F : Ω → E := (Lp.aestronglyMeasurable f).mk f with hF_def
  have hF_sm : StronglyMeasurable F := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hFf : (f : Ω → E) =ᵐ[P] F := (Lp.aestronglyMeasurable f).ae_eq_mk
  set c : G → Lp E p P := fun g =>
    Lp.compMeasurePreserving (fun x : Ω => g⁻¹ • x) (hμ g⁻¹) f with hc_def
  have hc_coeFn (g : G) : (c g : Ω → E) =ᵐ[P] (f : Ω → E) ∘ (fun x => g⁻¹ • x) :=
    Lp.coeFn_compMeasurePreserving f (hμ g⁻¹)
  have hc_const (g : G) : c g = f := by
    apply Lp.ext
    refine (hc_coeFn g).trans ?_
    simpa [Function.comp_def] using hf_inv g⁻¹
  have hc_eq : c = fun _ => f := funext hc_const
  have hc_int : Integrable c (TauCeti.haarProb G) := by
    rw [hc_eq]
    exact integrable_const f
  have hc_integral : ∫ g, c g ∂TauCeti.haarProb G = f := by
    rw [hc_eq, integral_const]
    simp
  set X : G → Ω → E := fun g x => F (g⁻¹ • x) with hX_def
  have hX_sm : StronglyMeasurable (Function.uncurry X) := by
    have hφ_meas : Measurable (fun p : G × Ω => p.1⁻¹ • p.2) := by
      have h₁ : Measurable (fun p : G × Ω => (p.1⁻¹, p.2)) :=
        measurable_fst.inv.prodMk measurable_snd
      exact measurable_smul.comp h₁
    exact hF_sm.comp_measurable hφ_meas
  have heq : ∀ᵐ g ∂TauCeti.haarProb G, (c g : Ω → E) =ᵐ[P] X g := by
    refine ae_of_all _ fun g => ?_
    refine (hc_coeFn g).trans ?_
    have h_pull := (hμ g⁻¹).quasiMeasurePreserving.ae_eq_comp hFf
    simpa [X, Function.comp_def] using h_pull
  have h_main := hc_int.coeFn_integral_Lp (μ := TauCeti.haarProb G) (P := P)
    hX_sm.aestronglyMeasurable heq
  rw [hc_integral] at h_main
  change (f : Ω → E) =ᵐ[P] (fun ω => ∫ g : G, F (g⁻¹ • ω) ∂TauCeti.haarProb G) at h_main
  unfold haarAvg
  exact h_main

/-- **Invariant Lᵖ descent.**  Let the compact group `G` act measure-preservingly on `(Ω, P)`,
let `f : Lp E p P` be invariant under the action, and let `q : Ω → Y` be a measurable map with a
measurable section `s` whose orbits cover `Ω`.  Then `f` descends to `Y`: there is a strongly
measurable `χ : Y → E` with `MemLp χ p (P.map q)` and `f =ᵐ[P] χ ∘ q`. -/
theorem invariant_lp_descent {P : Measure Ω} [SFinite P]
    (hμ : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) P P)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp E p P)
    (hf_inv : ∀ g : G, (fun x => (f : Ω → E) (g • x)) =ᵐ[P] (f : Ω → E))
    (q : Ω → Y) (hq : Measurable q) (s : Y → Ω) (hs : Measurable s)
    (_hqs : ∀ y, q (s y) = y) (horbit : ∀ x, ∃ g : G, g • s (q x) = x) :
    ∃ χ : Y → E, StronglyMeasurable χ ∧ MemLp χ p (P.map q) ∧ (f : Ω → E) =ᵐ[P] χ ∘ q := by
  set F : Ω → E := (Lp.aestronglyMeasurable f).mk f with hF_def
  have hF_sm : StronglyMeasurable F := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have havg_sm : StronglyMeasurable (haarAvg G F) := stronglyMeasurable_haarAvg hF_sm
  have hf_avg : (f : Ω → E) =ᵐ[P] haarAvg G F := ae_eq_haarAvg_mk hμ f hf_inv
  set χ : Y → E := haarAvg G F ∘ s with hχ_def
  have hχ_sm : StronglyMeasurable χ := havg_sm.comp_measurable hs
  have hχq_eq : χ ∘ q = haarAvg G F := by
    funext x
    obtain ⟨g, hg⟩ := horbit x
    calc
      (χ ∘ q) x = haarAvg G F (s (q x)) := rfl
      _ = haarAvg G F (g • s (q x)) := (haarAvg_smul F g (s (q x))).symm
      _ = haarAvg G F x := by rw [hg]
  refine ⟨χ, hχ_sm, ?_, ?_⟩
  · -- `MemLp χ p (P.map q)`, via the measure-preserving map `q` into `P.map q`.
    rw [memLp_map_measure_iff hχ_sm.aestronglyMeasurable hq.aemeasurable, hχq_eq]
    exact MemLp.ae_eq hf_avg (Lp.memLp f)
  · -- `f =ᵐ[P] χ ∘ q`.
    rw [hχq_eq]
    exact hf_avg

end CompactGroupCNN.Compact
