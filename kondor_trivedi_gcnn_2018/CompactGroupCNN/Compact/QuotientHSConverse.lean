module

public import Mathlib
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Compact.RegularRepresentation
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import CompactGroupCNN.Core.Basic
public import CompactGroupCNN.Compact.QuotientL2
public import CompactGroupCNN.Compact.InvariantDescent
public import CompactGroupCNN.Compact.KernelInvariance
public import CompactGroupCNN.Compact.Convolution
public import CompactGroupCNN.Compact.GroupHSConverse

@[expose] public section

namespace CompactGroupCNN.Compact

open MeasureTheory TauCeti
open scoped ENNReal CompactGroupCNN.Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableMul₂ G] [MeasurableInv G]

noncomputable section

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem measurePreserving_prod_mulRight_id (k : G) :
    MeasurePreserving (Prod.map (fun x : G => x * k) id)
      ((haarProb G).prod (haarProb G)) ((haarProb G).prod (haarProb G)) :=
  (measurePreserving_mul_right (haarProb G) k).prod (MeasurePreserving.id (haarProb G))

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem measurePreserving_prod_id_mulRight (h : G) :
    MeasurePreserving (Prod.map id (fun y : G => y * h))
      ((haarProb G).prod (haarProb G)) ((haarProb G).prod (haarProb G)) :=
  (MeasurePreserving.id (haarProb G)).prod (measurePreserving_mul_right (haarProb G) h)

theorem ae_eq_of_comp_ae_eq_of_measurePreserving
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {Q : Measure Y} {q : Ω → Y}
    (hq : Measurable q) (hqmp : MeasurePreserving q P Q)
    {f g : Y → ℂ} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (h : (f ∘ q) =ᵐ[P] (g ∘ q)) : f =ᵐ[Q] g := by
  have h' : ∀ᵐ p ∂P, (fun y => f y = g y) (q p) := h
  have h'' := (ae_map_iff hq.aemeasurable
    (measurableSet_eq_fun hf.measurable hg.measurable)).mpr h'
  rwa [hqmp.map_eq] at h''

theorem quotient_hs_converse (H K : Subgroup G)
    (T : Lp ℂ 2 (quotientMeasure (haarProb G) H) →L[ℂ] Lp ℂ 2 (quotientMeasure (haarProb G) K))
    (hHS : schattenGauge 2 T < ∞)
    (hEquiv : ∀ (g : G) (f : Lp ℂ 2 (quotientMeasure (haarProb G) H)),
      T (lpTranslateQuotient (haarProb G) H g f) =
        lpTranslateQuotient (haarProb G) K g (T f)) :
    ∃ χ : G → ℂ,
      MemLp χ 2 (haarProb G) ∧
      (∀ h : H, ∀ᵐ w ∂(haarProb G), χ ((h : G) * w) = χ w) ∧
      (∀ k : K, ∀ᵐ w ∂(haarProb G), χ (w * (k : G)) = χ w) ∧
      ∃ K₀ : Lp ℂ 2 ((quotientMeasure (haarProb G) K).prod (quotientMeasure (haarProb G) H)),
        integralOperatorL2 (quotientMeasure (haarProb G) K) (quotientMeasure (haarProb G) H) K₀ = T ∧
        (Lp.compMeasurePreserving
          (Prod.map (QuotientGroup.mk : G → G ⧸ K) (QuotientGroup.mk : G → G ⧸ H))
          ((measurePreserving_quotientMk (haarProb G) K).prod
            (measurePreserving_quotientMk (haarProb G) H))
          K₀ : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)]
          fun p => χ (p.2⁻¹ * p.1) := by
  rcases (exists_integralOperatorL2_eq_iff
    (μ := quotientMeasure (haarProb G) K) (ν := quotientMeasure (haarProb G) H) (𝕜 := ℂ)).mpr hHS
    with ⟨K₀, hK₀⟩
  have hμ_mp : ∀ g : G, MeasurePreserving (fun x : G ⧸ K => g • x)
      (quotientMeasure (haarProb G) K) (quotientMeasure (haarProb G) K) :=
    fun g => measurePreserving_smul_quotientMeasure (haarProb G) K g
  have hν_mp : ∀ g : G, MeasurePreserving (fun x : G ⧸ H => g • x)
      (quotientMeasure (haarProb G) H) (quotientMeasure (haarProb G) H) :=
    fun g => measurePreserving_smul_quotientMeasure (haarProb G) H g
  have hEquiv' : ∀ (g : G) (f : Lp ℂ 2 (quotientMeasure (haarProb G) H)),
      T (U hν_mp g f) = V hμ_mp g (T f) := by
    intro g f
    have hU : U hν_mp g f = lpTranslateQuotient (haarProb G) H g f := by
      simp [U, lpTranslateQuotient]
    have hV : V hμ_mp g (T f) = lpTranslateQuotient (haarProb G) K g (T f) := by
      simp [V, lpTranslateQuotient]
    rw [hU, hV]
    exact hEquiv g f
  have hK₀_kernel : IsKernelOperatorL2 T
      (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) := by
    rw [← hK₀]
    exact isKernelOperatorL2_integralOperatorL2 K₀
  have hK₀_inv : ∀ g : G, (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) =ᵐ[
      (quotientMeasure (haarProb G) K).prod (quotientMeasure (haarProb G) H)]
      fun p => (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) (g • p.1, g • p.2) := by
    intro g
    exact kernel_diagonal_invariance hμ_mp hν_mp T hEquiv'
      (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) (Lp.memLp K₀) hK₀_kernel g
  let φ : G × G → (G ⧸ K) × (G ⧸ H) :=
    Prod.map (QuotientGroup.mk : G → G ⧸ K) (QuotientGroup.mk : G → G ⧸ H)
  have hφ_mp : MeasurePreserving φ ((haarProb G).prod (haarProb G))
      ((quotientMeasure (haarProb G) K).prod (quotientMeasure (haarProb G) H)) := by
    dsimp [φ]
    exact (measurePreserving_quotientMk (haarProb G) K).prod
      (measurePreserving_quotientMk (haarProb G) H)
  let Klift : Lp ℂ 2 ((haarProb G).prod (haarProb G)) :=
    Lp.compMeasurePreserving φ hφ_mp K₀
  have hKlift_coeFn : (Klift : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)]
      (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) ∘ φ := by
    dsimp [Klift]
    exact Lp.coeFn_compMeasurePreserving K₀ hφ_mp
  have hφ_diag (g : G) (p : G × G) :
      φ (g * p.1, g * p.2) = (g • (φ p).1, g • (φ p).2) := by
    rcases p with ⟨x, y⟩
    simp [φ, MulAction.Quotient.smul_mk]
  have hKlift_inv : ∀ g : G, (fun p : G × G =>
      (Klift : G × G → ℂ) (g * p.1, g * p.2)) =ᵐ[(haarProb G).prod (haarProb G)]
      (Klift : G × G → ℂ) := by
    intro g
    have h₁ := hφ_mp.quasiMeasurePreserving.ae_eq_comp (hK₀_inv g)
    have h₂ := (measurePreserving_diag_mulLeft g).quasiMeasurePreserving.ae_eq_comp hKlift_coeFn
    have h₃ : ((K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) ∘ φ) ∘
        (fun p : G × G => (g * p.1, g * p.2)) =ᵐ[(haarProb G).prod (haarProb G)]
        (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) ∘ φ := by
      filter_upwards [h₁.symm] with p hp
      change (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) (φ (g * p.1, g * p.2)) =
        (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) (φ p)
      rw [hφ_diag]
      exact hp
    have h₄ : (Klift : G × G → ℂ) ∘ (fun p : G × G => (g * p.1, g * p.2)) =ᵐ[
        (haarProb G).prod (haarProb G)] (Klift : G × G → ℂ) :=
      h₂.trans (h₃.trans hKlift_coeFn.symm)
    simpa [Function.comp_def] using h₄
  let q : G × G → G := fun p => p.2⁻¹ * p.1
  let s : G → G × G := fun w => (w, 1)
  have hμ_action : ∀ g : G, MeasurePreserving (fun p : G × G => g • p)
      ((haarProb G).prod (haarProb G)) ((haarProb G).prod (haarProb G)) := by
    intro g
    change MeasurePreserving (Prod.map (fun x : G => g * x) (fun x : G => g * x))
      ((haarProb G).prod (haarProb G)) ((haarProb G).prod (haarProb G))
    exact (measurePreserving_mul_left (haarProb G) g).prod
      (measurePreserving_mul_left (haarProb G) g)
  have hKlift_inv' : ∀ g : G, (fun p : G × G => (Klift : G × G → ℂ) (g • p)) =ᵐ[
      (haarProb G).prod (haarProb G)] (Klift : G × G → ℂ) := by
    intro g
    simpa [Prod.smul_def, smul_eq_mul] using hKlift_inv g
  have hq_meas : Measurable q := by
    dsimp [q]
    exact measurable_snd.inv.mul measurable_fst
  have hs_meas : Measurable s := by
    dsimp [s]
    exact measurable_id.prodMk measurable_const
  have hqs : ∀ y, q (s y) = y := by
    intro y
    simp [q, s]
  have horbit : ∀ x : G × G, ∃ g : G, g • s (q x) = x := by
    rintro ⟨x, y⟩
    refine ⟨y, ?_⟩
    simp [q, s, Prod.smul_def, smul_eq_mul]
  have hq_mp : MeasurePreserving q ((haarProb G).prod (haarProb G)) (haarProb G) := by
    have hswap := measurePreserving_prod_inv_mul_swap (haarProb G) (haarProb G)
    have hsnd := measurePreserving_snd (μ := haarProb G) (ν := haarProb G)
    simpa [q, Function.comp_def] using hsnd.comp hswap
  rcases invariant_lp_descent (P := (haarProb G).prod (haarProb G)) (hμ := hμ_action)
    (f := Klift) (hf_inv := hKlift_inv') (q := q) (hq := hq_meas) (s := s) (hs := hs_meas)
    (_hqs := hqs) (horbit := horbit) with ⟨χ, hχ_sm, hχ_mem, hKlift_eq⟩
  have hχ_mem' : MemLp χ 2 (haarProb G) := by
    rw [hq_mp.map_eq] at hχ_mem
    exact hχ_mem
  have hKlift_factor : (Klift : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)]
      fun p => χ (p.2⁻¹ * p.1) := by
    simpa [q, Function.comp_def] using hKlift_eq
  have hKlift_right_K (k : K) : (fun p : G × G =>
      (Klift : G × G → ℂ) (p.1 * (k : G), p.2)) =ᵐ[(haarProb G).prod (haarProb G)]
      (Klift : G × G → ℂ) := by
    let ψ : G × G → G × G := Prod.map (fun x : G => x * (k : G)) id
    have hψ_mp : MeasurePreserving ψ ((haarProb G).prod (haarProb G))
        ((haarProb G).prod (haarProb G)) := by
      dsimp [ψ]
      exact measurePreserving_prod_mulRight_id (k : G)
    have hφ_ψ : φ ∘ ψ = φ := by
      ext ⟨x, y⟩ <;> simp [φ, ψ, Prod.map_apply, id_eq, QuotientGroup.mk_mul_of_mem _ k.property]
    have h_pull : (Klift : G × G → ℂ) ∘ ψ =ᵐ[(haarProb G).prod (haarProb G)]
        ((K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) ∘ φ) ∘ ψ :=
      hψ_mp.quasiMeasurePreserving.ae_eq_comp hKlift_coeFn
    have h_same : ((K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) ∘ φ) ∘ ψ =
        (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) ∘ φ := by
      rw [Function.comp_assoc, hφ_ψ]
    rw [h_same] at h_pull
    have h_eq : (fun p : G × G => (Klift : G × G → ℂ) (p.1 * (k : G), p.2)) =
        (Klift : G × G → ℂ) ∘ ψ := by
      ext ⟨x, y⟩
      simp [ψ, Prod.map]
    rw [h_eq]
    exact h_pull.trans hKlift_coeFn.symm
  have hKlift_right_H (h : H) : (fun p : G × G =>
      (Klift : G × G → ℂ) (p.1, p.2 * (h : G))) =ᵐ[(haarProb G).prod (haarProb G)]
      (Klift : G × G → ℂ) := by
    let ψ : G × G → G × G := Prod.map id (fun y : G => y * (h : G))
    have hψ_mp : MeasurePreserving ψ ((haarProb G).prod (haarProb G))
        ((haarProb G).prod (haarProb G)) := by
      dsimp [ψ]
      exact measurePreserving_prod_id_mulRight (h : G)
    have hφ_ψ : φ ∘ ψ = φ := by
      ext ⟨x, y⟩ <;> simp [φ, ψ, Prod.map_apply, id_eq, QuotientGroup.mk_mul_of_mem _ h.property]
    have h_pull : (Klift : G × G → ℂ) ∘ ψ =ᵐ[(haarProb G).prod (haarProb G)]
        ((K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) ∘ φ) ∘ ψ :=
      hψ_mp.quasiMeasurePreserving.ae_eq_comp hKlift_coeFn
    have h_same : ((K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) ∘ φ) ∘ ψ =
        (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) ∘ φ := by
      rw [Function.comp_assoc, hφ_ψ]
    rw [h_same] at h_pull
    have h_eq : (fun p : G × G => (Klift : G × G → ℂ) (p.1, p.2 * (h : G))) =
        (Klift : G × G → ℂ) ∘ ψ := by
      ext ⟨x, y⟩
      simp [ψ, Prod.map]
    rw [h_eq]
    exact h_pull.trans hKlift_coeFn.symm
  have hχ_right_K (k : K) : ∀ᵐ w ∂(haarProb G), χ (w * (k : G)) = χ w := by
    let ψ : G × G → G × G := Prod.map (fun x : G => x * (k : G)) id
    have hψ_mp : MeasurePreserving ψ ((haarProb G).prod (haarProb G))
        ((haarProb G).prod (haarProb G)) := by
      dsimp [ψ]
      exact measurePreserving_prod_mulRight_id (k : G)
    have hKψ : (Klift : G × G → ℂ) ∘ ψ =ᵐ[(haarProb G).prod (haarProb G)]
        (Klift : G × G → ℂ) := by
      simpa [ψ, Prod.map, Function.comp_def] using hKlift_right_K k
    have h_factor_ψ : (Klift : G × G → ℂ) ∘ ψ =ᵐ[(haarProb G).prod (haarProb G)]
        (fun p => χ (p.2⁻¹ * p.1)) ∘ ψ :=
      hψ_mp.quasiMeasurePreserving.ae_eq_comp hKlift_factor
    have h_comp_eq : (fun p => χ (p.2⁻¹ * p.1)) ∘ ψ =
        (fun p : G × G => χ (q p * (k : G))) := by
      ext ⟨x, y⟩
      simp [ψ, q, Prod.map, mul_assoc]
    rw [h_comp_eq] at h_factor_ψ
    have hKlift_factor_q : (Klift : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)]
        (fun p => χ (q p)) := by
      simpa [q, Function.comp_def] using hKlift_factor
    have h_chi_q : (fun p : G × G => χ (q p * (k : G))) =ᵐ[(haarProb G).prod (haarProb G)]
        (fun p => χ (q p)) :=
      h_factor_ψ.symm.trans (hKψ.trans hKlift_factor_q)
    have h_translated_sm : StronglyMeasurable (fun w : G => χ (w * (k : G))) :=
      hχ_sm.comp_measurable (measurable_id.mul_const (k : G))
    exact ae_eq_of_comp_ae_eq_of_measurePreserving hq_meas hq_mp h_translated_sm hχ_sm
      (by simpa [Function.comp_def] using h_chi_q)
  have hχ_left_H (h : H) : ∀ᵐ w ∂(haarProb G), χ ((h : G) * w) = χ w := by
    let ψ : G × G → G × G := Prod.map id (fun y : G => y * (h⁻¹ : H))
    have hψ_mp : MeasurePreserving ψ ((haarProb G).prod (haarProb G))
        ((haarProb G).prod (haarProb G)) := by
      dsimp [ψ]
      exact measurePreserving_prod_id_mulRight ((h⁻¹ : H) : G)
    have hKψ : (Klift : G × G → ℂ) ∘ ψ =ᵐ[(haarProb G).prod (haarProb G)]
        (Klift : G × G → ℂ) := by
      simpa [ψ, Prod.map, Function.comp_def] using hKlift_right_H (h⁻¹ : H)
    have h_factor_ψ : (Klift : G × G → ℂ) ∘ ψ =ᵐ[(haarProb G).prod (haarProb G)]
        (fun p => χ (p.2⁻¹ * p.1)) ∘ ψ :=
      hψ_mp.quasiMeasurePreserving.ae_eq_comp hKlift_factor
    have h_comp_eq : (fun p => χ (p.2⁻¹ * p.1)) ∘ ψ =
        (fun p : G × G => χ ((h : G) * q p)) := by
      ext ⟨x, y⟩
      simp [ψ, q, Prod.map, mul_assoc]
    rw [h_comp_eq] at h_factor_ψ
    have hKlift_factor_q : (Klift : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)]
        (fun p => χ (q p)) := by
      simpa [q, Function.comp_def] using hKlift_factor
    have h_chi_q : (fun p : G × G => χ ((h : G) * q p)) =ᵐ[(haarProb G).prod (haarProb G)]
        (fun p => χ (q p)) :=
      h_factor_ψ.symm.trans (hKψ.trans hKlift_factor_q)
    have h_translated_sm : StronglyMeasurable (fun w : G => χ ((h : G) * w)) :=
      hχ_sm.comp_measurable (measurable_const_mul (h : G))
    exact ae_eq_of_comp_ae_eq_of_measurePreserving hq_meas hq_mp h_translated_sm hχ_sm
      (by simpa [Function.comp_def] using h_chi_q)
  refine ⟨χ, hχ_mem', hχ_left_H, hχ_right_K, K₀, hK₀, ?_⟩
  simpa [Klift, φ, Function.comp_def] using hKlift_factor

theorem aestronglyMeasurable_prod_left_section {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {K : α × β → ℂ} (hK : AEStronglyMeasurable K (μ.prod ν)) :
    ∀ᵐ x ∂μ, AEStronglyMeasurable (fun y => K (x, y)) ν := by
  filter_upwards [Measure.ae_ae_of_ae_prod hK.ae_eq_mk] with x hx
  refine ⟨fun y => hK.mk K (x, y), ?_, ?_⟩
  · apply StronglyMeasurable.of_uncurry_left (f := fun x y => hK.mk K (x, y)) (x := x)
    rw [Function.uncurry_def]
    exact hK.stronglyMeasurable_mk
  · exact hx

theorem quotient_hs_converse_convolution (H K : Subgroup G)
    (T : Lp ℂ 2 (quotientMeasure (haarProb G) H) →L[ℂ] Lp ℂ 2 (quotientMeasure (haarProb G) K))
    (hHS : schattenGauge 2 T < ∞)
    (hEquiv : ∀ (g : G) (f : Lp ℂ 2 (quotientMeasure (haarProb G) H)),
      T (lpTranslateQuotient (haarProb G) H g f) =
        lpTranslateQuotient (haarProb G) K g (T f)) :
    ∃ χ : G → ℂ,
      MemLp χ 2 (haarProb G) ∧
      (∀ h : H, ∀ᵐ w ∂(haarProb G), χ ((h : G) * w) = χ w) ∧
      (∀ k : K, ∀ᵐ w ∂(haarProb G), χ (w * (k : G)) = χ w) ∧
      ∀ f : Lp ℂ 2 (quotientMeasure (haarProb G) H),
        ((T f : G ⧸ K → ℂ) ∘ (QuotientGroup.mk : G → G ⧸ K)) =ᵐ[haarProb G]
          fun u => convolution (haarProb G) (f : G ⧸ H → ℂ) χ u := by
  rcases quotient_hs_converse H K T hHS hEquiv with
    ⟨χ, hχ_mem, hχ_H, hχ_K, K₀, hK₀, hfactor⟩
  refine ⟨χ, hχ_mem, hχ_H, hχ_K, ?_⟩
  intro f
  let φ : G × G → (G ⧸ K) × (G ⧸ H) :=
    Prod.map (QuotientGroup.mk : G → G ⧸ K) (QuotientGroup.mk : G → G ⧸ H)
  have hφ_mp : MeasurePreserving φ ((haarProb G).prod (haarProb G))
      ((quotientMeasure (haarProb G) K).prod (quotientMeasure (haarProb G) H)) := by
    dsimp [φ]
    exact (measurePreserving_quotientMk (haarProb G) K).prod
      (measurePreserving_quotientMk (haarProb G) H)
  let Klift : Lp ℂ 2 ((haarProb G).prod (haarProb G)) :=
    Lp.compMeasurePreserving φ hφ_mp K₀
  have hKlift_coeFn : (Klift : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)]
      (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) ∘ φ := by
    dsimp [Klift]
    exact Lp.coeFn_compMeasurePreserving K₀ hφ_mp
  have hfactor' : (Klift : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)]
      fun p => χ (p.2⁻¹ * p.1) := by
    simpa [Klift, φ, Function.comp_def] using hfactor
  have hTf : (T f : G ⧸ K → ℂ) =ᵐ[quotientMeasure (haarProb G) K]
      fun x => ∫ y, (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) (x, y) * (f : G ⧸ H → ℂ) y
        ∂quotientMeasure (haarProb G) H := by
    rw [← hK₀]
    exact coeFn_integralOperatorL2 K₀ f
  have hπK_mp := measurePreserving_quotientMk (haarProb G) K
  have h_pull := hπK_mp.quasiMeasurePreserving.ae_eq_comp hTf
  have hKsections : ∀ᵐ x ∂quotientMeasure (haarProb G) K,
      AEStronglyMeasurable (fun y => (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ) (x, y))
        (quotientMeasure (haarProb G) H) :=
    aestronglyMeasurable_prod_left_section (Lp.aestronglyMeasurable K₀)
  have hKsectionsG : ∀ᵐ u ∂haarProb G,
      AEStronglyMeasurable (fun y => (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ)
        ((QuotientGroup.mk : G → G ⧸ K) u, y)) (quotientMeasure (haarProb G) H) :=
    hπK_mp.quasiMeasurePreserving.ae hKsections
  have hcoe_sections := Measure.ae_ae_of_ae_prod hKlift_coeFn
  have hfactor_sections := Measure.ae_ae_of_ae_prod hfactor'
  filter_upwards [h_pull, hKsectionsG, hcoe_sections, hfactor_sections] with u hu hsec hcoe hfac
  calc
    ((T f : G ⧸ K → ℂ) ∘ (QuotientGroup.mk : G → G ⧸ K)) u =
        ∫ y, (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ)
          ((QuotientGroup.mk : G → G ⧸ K) u, y) * (f : G ⧸ H → ℂ) y
          ∂quotientMeasure (haarProb G) H := by
      simpa [Function.comp_def] using hu
    _ = ∫ v, (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ)
          ((QuotientGroup.mk : G → G ⧸ K) u, (QuotientGroup.mk : G → G ⧸ H) v) *
          (f : G ⧸ H → ℂ) (QuotientGroup.mk v) ∂haarProb G := by
      have hF : AEStronglyMeasurable (fun y => (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ)
          ((QuotientGroup.mk : G → G ⧸ K) u, y) * (f : G ⧸ H → ℂ) y)
          (quotientMeasure (haarProb G) H) :=
        hsec.mul (Lp.aestronglyMeasurable f)
      simpa [quotientMeasure, Function.comp_def] using
        (integral_map (measurable_quotientMk H).aemeasurable hF)
    _ = ∫ v, χ (v⁻¹ * u) * (f : G ⧸ H → ℂ) (QuotientGroup.mk v) ∂haarProb G := by
      apply integral_congr_ae
      filter_upwards [hcoe, hfac] with v hv₁ hv₂
      have hKv : (K₀ : (G ⧸ K) × (G ⧸ H) → ℂ)
          ((QuotientGroup.mk : G → G ⧸ K) u, (QuotientGroup.mk : G → G ⧸ H) v) =
          χ (v⁻¹ * u) := by
        have h := hv₁.symm.trans hv₂
        simpa [φ, Function.comp_def] using h
      rw [hKv]
    _ = convolution (haarProb G) (f : G ⧸ H → ℂ) χ u := by
      let Φ : G → G := fun v => v⁻¹ * u
      have hΦ_mp : MeasurePreserving Φ (haarProb G) (haarProb G) := by
        have h := (measurePreserving_mul_right (haarProb G) u).comp
          (Measure.measurePreserving_inv (haarProb G))
        simpa [Φ, Function.comp_def] using h
      have hΦ_emb : MeasurableEmbedding Φ := by
        have h := (measurableEmbedding_mulRight u).comp measurableEmbedding_inv
        simpa [Φ, Function.comp_def] using h
      let F : G → ℂ := fun w => (f : G ⧸ H → ℂ) (QuotientGroup.mk (u * w⁻¹)) * χ w
      have hInt := hΦ_mp.integral_comp hΦ_emb F
      unfold convolution
      change (∫ v, χ (v⁻¹ * u) * (f : G ⧸ H → ℂ) (QuotientGroup.mk v) ∂haarProb G) =
        ∫ w, F w ∂haarProb G
      rw [← hInt]
      apply integral_congr_ae
      filter_upwards [] with v
      simp [F, Φ, mul_comm]


end

end CompactGroupCNN.Compact
