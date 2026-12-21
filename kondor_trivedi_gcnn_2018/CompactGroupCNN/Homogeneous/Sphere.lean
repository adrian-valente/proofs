module

public import Mathlib
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.RepresentationTheory.Compact.Haar
public import CompactGroupCNN.Core.Basic
public import CompactGroupCNN.Compact.QuotientL2
public import CompactGroupCNN.Homogeneous.Lp
public import CompactGroupCNN.Homogeneous.Measure
public import CompactGroupCNN.Homogeneous.Converse

@[expose] public section

namespace CompactGroupCNN.Homogeneous.Sphere

open Matrix MeasureTheory Set MulAction TauCeti
open scoped Topology InnerProduct Pointwise ENNReal Uniformity CompactGroupCNN.Compact

abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ
abbrev E3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev S2 := Metric.sphere (0 : E3) 1

instance : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℝ))

instance : (𝓤 (Matrix (Fin 3) (Fin 3) ℝ)).IsCountablyGenerated :=
  inferInstanceAs ((𝓤 (Fin 3 → Fin 3 → ℝ)).IsCountablyGenerated)

instance : PolishSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
  inferInstanceAs (PolishSpace (Fin 3 → Fin 3 → ℝ))

instance : (𝓤 SO3).IsCountablyGenerated :=
  inferInstanceAs
    ((𝓤 (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))).IsCountablyGenerated)

instance : SecondCountableTopology SO3 :=
  TopologicalSpace.Subtype.secondCountableTopology
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))

instance : ContinuousInv SO3 := by
  constructor
  rw [continuous_induced_rng]
  have h : (Subtype.val ∘ fun A : SO3 => A⁻¹) =
      (fun A : SO3 => star (A : Matrix (Fin 3) (Fin 3) ℝ)) := by funext A; rfl
  rw [h]
  exact continuous_star.comp continuous_subtypeVal

instance : IsTopologicalGroup SO3 :=
  { (inferInstance : ContinuousMul SO3), (inferInstance : ContinuousInv SO3) with }

theorem norm_smul_SO3 (A : SO3) (v : E3) : ‖A • v‖ = ‖v‖ := by
  have hA : A.valᵀ * A.val = 1 := by
    have h := (Matrix.mem_specialOrthogonalGroup_iff (n := Fin 3) (R := ℝ)).mp A.property
    exact (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).mp h.1
  have hsq : ‖A • v‖ ^ 2 = ‖v‖ ^ 2 := by
    calc
      ‖A • v‖ ^ 2 = inner ℝ (A • v) (A • v) := by rw [real_inner_self_eq_norm_sq]
      _ = (A • v).ofLp ⬝ᵥ (A • v).ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp
      _ = (A.val *ᵥ v.ofLp) ⬝ᵥ (A.val *ᵥ v.ofLp) := rfl
      _ = v.ofLp ⬝ᵥ (A.valᵀ *ᵥ (A.val *ᵥ v.ofLp)) := by rw [Matrix.dotProduct_transpose_mulVec]
      _ = v.ofLp ⬝ᵥ ((A.valᵀ * A.val) *ᵥ v.ofLp) := by rw [Matrix.mulVec_mulVec]
      _ = v.ofLp ⬝ᵥ (1 *ᵥ v.ofLp) := by rw [hA]
      _ = v.ofLp ⬝ᵥ v.ofLp := by rw [Matrix.one_mulVec]
      _ = inner ℝ v v := by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp
      _ = ‖v‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

instance : ContinuousSMul SO3 E3 := by
  constructor
  rw [continuous_induced_rng]
  rw [continuous_pi_iff]
  intro i
  simp only [Function.comp_apply]
  have h : (fun p : SO3 × E3 => (p.1 • p.2).ofLp i) =
      (fun p : SO3 × E3 => ∑ j : Fin 3, p.1.val i j * p.2.ofLp j) := by funext p; rfl
  rw [h]
  refine continuous_finsetSum Finset.univ fun j _ => ?_
  have hEntry (i j : Fin 3) : Continuous (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j) := by fun_prop
  have h1 : Continuous (fun p : SO3 × E3 => p.1.val i j) :=
    (hEntry i j).comp (continuous_subtypeVal.comp continuous_fst)
  have h2 : Continuous (fun p : SO3 × E3 => p.2.ofLp j) := by fun_prop
  exact h1.mul h2

instance : SMul SO3 S2 := ⟨fun A x => ⟨A • (x : E3), by
  have hx := x.property
  rw [mem_sphere_zero_iff_norm] at hx ⊢
  rw [norm_smul_SO3, hx]⟩⟩

instance : MulAction SO3 S2 where
  one_smul x := Subtype.ext (one_smul SO3 (x : E3))
  mul_smul A B x := Subtype.ext (mul_smul A B (x : E3))

instance : ContinuousSMul SO3 S2 := by
  constructor
  rw [continuous_induced_rng]
  have h : (Subtype.val ∘ fun p : SO3 × S2 => p.1 • p.2) =
      (fun p : SO3 × E3 => p.1 • p.2) ∘ (fun p : SO3 × S2 => (p.1, (p.2 : E3))) := by
    funext p; rfl
  rw [h]
  exact continuous_smul.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

def e3 : S2 := ⟨WithLp.toLp 2 (V := Fin 3 → ℝ) (fun i => if i = 2 then (1 : ℝ) else 0), by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  simp⟩

noncomputable def isoOf (A : SO3) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.mk
    { toFun := fun z => A • z
      invFun := fun z => A⁻¹ • z
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      map_add' := fun x y => by simp [smul_add]
      map_smul' := fun r x => by
        apply WithLp.ofLp_injective (p := 2)
        change A.val.mulVec (r • x.ofLp) = r • (A.val.mulVec x.ofLp)
        rw [Matrix.mulVec_smul] }
    (norm_smul_SO3 A)

lemma measurableSet_cone {t : Set E3} (ht : MeasurableSet t) (htsub : t ⊆ Metric.sphere 0 1) :
    MeasurableSet (Set.Ioo (0 : ℝ) 1 • t) := by
  let g : E3 → E3 := fun y => ‖y‖⁻¹ • y
  have hg : Measurable g := by
    apply measurable_of_continuousOn_compl_singleton 0
    have hnorm_ne : ∀ y ∈ ({0}ᶜ : Set E3), ‖y‖ ≠ 0 := by
      intro y hy
      rw [mem_compl_iff, mem_singleton_iff] at hy
      exact norm_ne_zero_iff.mpr hy
    exact (continuous_norm.continuousOn.inv₀ hnorm_ne).smul continuousOn_id
  have hset : Set.Ioo (0 : ℝ) 1 • t = Metric.ball 0 1 ∩ {0}ᶜ ∩ g ⁻¹' t := by
    ext y; constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, x, hx, rfl⟩
      have hxnorm : ‖x‖ = 1 := by
        have := htsub hx; rw [mem_sphere_zero_iff_norm] at this; exact this
      have hx0 : x ≠ 0 := by
        rw [← norm_pos_iff, hxnorm]; norm_num
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, hxnorm, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
        exact hr1
      · simp [smul_ne_zero hr0.ne' hx0]
      · simp [g, norm_smul, hxnorm, Real.norm_eq_abs, abs_of_pos hr0, hr0.ne', smul_smul, hx]
    · rintro ⟨⟨hyball, hy0⟩, hgy⟩
      have hy0' : y ≠ 0 := by simpa using hy0
      have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0'
      have hlt : ‖y‖ < 1 := by rwa [mem_ball_zero_iff] at hyball
      refine ⟨‖y‖, ⟨hpos, hlt⟩, g y, hgy, ?_⟩
      simp [g, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy0')]
  rw [hset]
  exact (measurableSet_ball.inter (measurableSet_singleton 0).compl |>.inter (hg ht))

theorem toSphere_invariant (A : SO3) :
    MeasurePreserving (fun x : S2 => A • x) (volume.toSphere (E := E3)) volume.toSphere := by
  let f := isoOf A
  have hf_meas : Measurable (fun x : S2 => A • x) := measurable_const_smul A
  refine ⟨hf_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hf_meas hs]
  have hs' : MeasurableSet ((fun x : S2 => A • x) ⁻¹' s) := hs.preimage hf_meas
  rw [Measure.toSphere_apply' volume hs', Measure.toSphere_apply' volume hs]
  congr 1
  have himg : (Subtype.val '' ((fun x : S2 => A • x) ⁻¹' s)) = f ⁻¹' (Subtype.val '' s) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      show f (x : E3) ∈ Subtype.val '' s
      rw [show f (x : E3) = ((A • x : S2) : E3) from rfl]
      exact ⟨A • x, hx, rfl⟩
    · intro hy
      rw [Set.mem_preimage] at hy
      rcases hy with ⟨x, hx, hxeq⟩
      have hyS : y ∈ Metric.sphere (0 : E3) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have h1 : ‖f y‖ = 1 := by
          rw [← hxeq]; exact mem_sphere_zero_iff_norm.mp x.property
        rwa [LinearIsometryEquiv.norm_map] at h1
      let x' : S2 := ⟨y, hyS⟩
      have hphix' : (fun x : S2 => A • x) x' = x := by
        apply Subtype.ext
        show f y = (x : E3)
        rw [hxeq]
      refine ⟨x', ?_, rfl⟩
      rw [Set.mem_preimage]
      simpa [hphix'] using hx
  rw [himg]
  have hsmul : Set.Ioo (0 : ℝ) 1 • (f ⁻¹' (Subtype.val '' s)) =
      f ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext y; constructor
    · rintro ⟨r, hr, z, hz, rfl⟩
      rw [Set.mem_preimage]
      refine ⟨r, hr, f z, hz, ?_⟩
      simp [f, isoOf]
    · intro hy
      rw [Set.mem_preimage] at hy
      rcases hy with ⟨r, hr, t, ht, hty⟩
      have hty' : r • t = f y := by simpa using hty
      refine ⟨r, hr, f.symm t, ?_, ?_⟩
      · rw [Set.mem_preimage]; simpa using ht
      · calc
          r • f.symm t = f.symm (r • t) := by simp [f, isoOf]
          _ = f.symm (f y) := by rw [hty']
          _ = y := by simp
  rw [hsmul]
  have hcone_meas : MeasurableSet (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) :=
    measurableSet_cone
      ((MeasurableEmbedding.subtypeVal (Metric.isClosed_sphere (x := (0 : E3)) (ε := 1)).measurableSet).measurableSet_image.mpr hs)
      (by rintro y ⟨x, hx, rfl⟩; exact x.property)
  have hmp : MeasurePreserving f volume volume := LinearIsometryEquiv.measurePreserving f
  calc
    volume (f ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)))
        = (Measure.map f volume) (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      rw [Measure.map_apply hmp.measurable hcone_meas]
    _ = volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by rw [hmp.map_eq]

theorem eq_map_orbit_haarProb_of_invariant_sphere (h_trans : ∀ x y : S2, ∃ A : SO3, A • x = y)
    (ν : Measure S2) [IsProbabilityMeasure ν]
    [SMulInvariantMeasure SO3 S2 ν] :
    ν = Measure.map (fun g : SO3 => g • e3) (haarProb SO3) := by
  let haar := haarProb SO3
  let μ := Measure.map (fun g : SO3 => g • e3) haar
  have hμ_prob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  ext s hs
  let f : S2 → ℝ≥0∞ := s.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hs
  have hνs : ∫⁻ x, f x ∂ν = ν s := lintegral_indicator_one hs
  have hμs : ∫⁻ x, f x ∂μ = μ s := lintegral_indicator_one hs
  have h_orbit_meas : Measurable (fun g : SO3 => g • e3) := measurable_smul_const e3
  have h_inv (g : SO3) : ∫⁻ x, f (g • x) ∂ν = ∫⁻ x, f x ∂ν := by
    have hmap : Measure.map (fun x : S2 => g • x) ν = ν := by
      ext u hu
      rw [Measure.map_apply (measurable_const_smul g) hu, measure_preimage_smul ν g u]
    calc
      ∫⁻ x, f (g • x) ∂ν = ∫⁻ y, f y ∂(Measure.map (fun x : S2 => g • x) ν) :=
        (lintegral_map hf_meas (measurable_const_smul g)).symm
      _ = ∫⁻ y, f y ∂ν := by rw [hmap]
  have h_inner (x : S2) : ∫⁻ g : SO3, f (g • x) ∂haar = μ s := by
    obtain ⟨h, hh⟩ := h_trans e3 x
    calc
      ∫⁻ g : SO3, f (g • x) ∂haar = ∫⁻ g : SO3, f ((g * h) • e3) ∂haar := by
        refine lintegral_congr (fun g => ?_)
        rw [← hh, ← mul_smul]
      _ = ∫⁻ g' : SO3, f (g' • e3) ∂(Measure.map (fun g : SO3 => g * h) haar) :=
        (lintegral_map (hf_meas.comp h_orbit_meas) (measurable_mul_const h)).symm
      _ = ∫⁻ g' : SO3, f (g' • e3) ∂haar := by rw [map_mul_right_eq_self haar h]
      _ = ∫⁻ y, f y ∂μ := (lintegral_map hf_meas h_orbit_meas).symm
      _ = μ s := hμs
  have hF_meas : AEMeasurable (Function.uncurry (fun (g : SO3) (x : S2) => f (g • x)))
      (haar.prod ν) := by
    have hmeas : Measurable (Function.uncurry (fun (g : SO3) (x : S2) => f (g • x))) :=
      hf_meas.comp ((inferInstance : MeasurableSMul₂ SO3 S2).measurable_smul.comp
        (measurable_fst.prodMk measurable_snd))
    exact hmeas.aemeasurable
  calc
    ν s = ∫⁻ x, f x ∂ν := hνs.symm
    _ = ∫⁻ _g : SO3, ∫⁻ x, f x ∂ν ∂haar := by simp [lintegral_const]
    _ = ∫⁻ g : SO3, ∫⁻ x, f (g • x) ∂ν ∂haar := by
      refine lintegral_congr (fun g => ?_)
      rw [h_inv g]
    _ = ∫⁻ x, ∫⁻ g : SO3, f (g • x) ∂haar ∂ν := lintegral_lintegral_swap hF_meas
    _ = ∫⁻ _x, μ s ∂ν := by
      refine lintegral_congr (fun x => ?_)
      rw [h_inner x]
    _ = μ s := by simp [lintegral_const]

abbrev stab : Subgroup SO3 := MulAction.stabilizer SO3 e3

def quotMap : SO3 ⧸ stab → S2 := MulAction.ofQuotientStabilizer SO3 e3

lemma quotMap_bijective (h_trans : ∀ x y : S2, ∃ A : SO3, A • x = y) :
    Function.Bijective quotMap := by
  constructor
  · exact MulAction.injective_ofQuotientStabilizer SO3 e3
  · intro y
    obtain ⟨A, hA⟩ := h_trans e3 y
    refine ⟨QuotientGroup.mk A, ?_⟩
    rw [quotMap, MulAction.ofQuotientStabilizer_mk]
    exact hA

noncomputable def quotEquiv (h_trans : ∀ x y : S2, ∃ A : SO3, A • x = y) : (SO3 ⧸ stab) ≃ S2 :=
  Equiv.ofBijective quotMap (quotMap_bijective h_trans)

lemma measurable_quotMap : Measurable quotMap := by
  rw [QuotientGroup.measurable_from_quotient]
  have h : quotMap ∘ (QuotientGroup.mk : SO3 → SO3 ⧸ stab) = (fun g : SO3 => g • e3) := by
    funext g; simp [quotMap, MulAction.ofQuotientStabilizer_mk]
  rw [h]
  exact measurable_smul_const e3

lemma map_quotMap_quotientMeasure :
    Measure.map quotMap (CompactGroupCNN.Compact.quotientMeasure (haarProb SO3) stab) =
    Measure.map (fun g : SO3 => g • e3) (haarProb SO3) := by
  rw [CompactGroupCNN.Compact.quotientMeasure,
    Measure.map_map measurable_quotMap QuotientGroup.measurable_coe]
  rfl

noncomputable def normToSphere : Measure S2 :=
  (volume.toSphere (E := E3) univ)⁻¹ • volume.toSphere (E := E3)

instance : IsProbabilityMeasure normToSphere := by
  constructor
  rw [normToSphere]
  have hfin : volume.toSphere (E := E3) univ ≠ ∞ := measure_ne_top _ _
  have hne0 : volume.toSphere (E := E3) univ ≠ 0 := by
    intro h
    have hzero : volume.toSphere (E := E3) = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      exact h
    exact Measure.toSphere_ne_zero volume hzero
  simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.inv_mul_cancel hne0 hfin]

instance : SMulInvariantMeasure SO3 S2 normToSphere := by
  constructor
  intro g s hs
  rw [normToSphere]
  have hmeas : Measurable (fun x : S2 => g • x) := measurable_const_smul g
  have hpre : MeasurableSet ((fun x : S2 => g • x) ⁻¹' s) := hs.preimage hmeas
  simp only [smul_apply, smul_eq_mul]
  have hmap := (toSphere_invariant g).map_eq
  rw [← Measure.map_apply hmeas hs, hmap]

theorem haarPushforward_eq_normToSphere (h_trans : ∀ x y : S2, ∃ A : SO3, A • x = y) :
    Measure.map (fun g : SO3 => g • e3) (haarProb SO3) = normToSphere :=
  (eq_map_orbit_haarProb_of_invariant_sphere h_trans normToSphere).symm

theorem quotientMeasure_transports_to_normToSphere (h_trans : ∀ x y : S2, ∃ A : SO3, A • x = y) :
    Measure.map quotMap (CompactGroupCNN.Compact.quotientMeasure (haarProb SO3) stab) =
      normToSphere := by
  rw [map_quotMap_quotientMeasure, haarPushforward_eq_normToSphere h_trans]

noncomputable def matOf (f : E3 ≃ₗᵢ[ℝ] E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin 3) ℝ) f.toLinearMap

lemma extend_basis (x : S2) : ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 0 = (x : E3) := by
  have hx : ‖(x : E3)‖ = 1 := by
    have h := x.property; rw [mem_sphere_zero_iff_norm] at h; exact h
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 => (x : E3))) := by
    rw [orthonormal_subsingleton_iff]
    intro i; simp [hx]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp) hv
  refine ⟨b, ?_⟩
  simpa using hb 0 (by simp)

lemma matOf_mulVec (f : E3 ≃ₗᵢ[ℝ] E3) (z : E3) : (matOf f).mulVec z.ofLp = (f z).ofLp := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hMdef : matOf f = LinearMap.toMatrix b.toBasis b.toBasis f.toLinearMap := rfl
  have hrepr (w : E3) : b.toBasis.repr w = w.ofLp := by
    ext i; exact EuclideanSpace.basisFun_repr (Fin 3) ℝ w i
  rw [hMdef]
  have h := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis f.toLinearMap z
  simp only [hrepr] at h
  exact h

lemma matOf_orth (f : E3 ≃ₗᵢ[ℝ] E3) : star (matOf f) * matOf f = 1 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let e := LinearMap.toMatrixOrthonormal b
  have hMdef : matOf f = e f.toLinearMap := rfl
  rw [hMdef, ← map_star, ← map_mul]
  have hstar : star f.toLinearMap * f.toLinearMap = 1 := by
    rw [show star f.toLinearMap = LinearMap.adjoint f.toLinearMap from rfl]
    rw [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
    rw [Module.End.mul_eq_comp]
    ext z; simp
  rw [hstar, map_one]

lemma det_matOf (f : E3 ≃ₗᵢ[ℝ] E3) : (matOf f).det = LinearMap.det f.toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hMdef : matOf f = LinearMap.toMatrix b.toBasis b.toBasis f.toLinearMap := rfl
  rw [hMdef, LinearMap.det_toMatrix]

lemma toMatrix_perm_isometry (b : OrthonormalBasis (Fin 3) ℝ E3) (e : Equiv.Perm (Fin 3)) :
    let g : E3 ≃ₗᵢ[ℝ] E3 := b.repr.trans (b.reindex e).repr.symm
    LinearMap.toMatrix b.toBasis b.toBasis g.toLinearMap = Equiv.Perm.permMatrix ℝ e := by
  intro g
  ext i j
  simp only [g, LinearMap.toMatrix_apply, Equiv.Perm.permMatrix, Equiv.toPEquiv,
    PEquiv.toMatrix_apply]
  split_ifs <;> simp_all [Equiv.eq_symm_apply, eq_comm]

theorem exists_smul_eq_SO3 (x y : S2) : ∃ A : SO3, A • (x : E3) = (y : E3) := by
  obtain ⟨b_x, hb_x⟩ := extend_basis x
  obtain ⟨b_y, hb_y⟩ := extend_basis y
  let f : E3 ≃ₗᵢ[ℝ] E3 := b_x.repr.trans b_y.repr.symm
  let M := matOf f
  have hMvec := matOf_mulVec f
  have hMorth := matOf_orth f
  have hfx : f (x : E3) = (y : E3) := by
    have h : f (b_x 0) = b_y 0 := by simp [f]
    rw [hb_x, hb_y] at h; exact h
  have hMtrans : Mᵀ * M = 1 := by
    have hstar : star M = Mᵀ := by simp [Matrix.star_eq_conjTranspose, M]
    rw [hstar] at hMorth; exact hMorth
  have hMmemO : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).mpr hMtrans
  have hdet_sq : M.det * M.det = 1 := by
    have h := congrArg Matrix.det hMtrans
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact h
  by_cases hdet : M.det = 1
  · refine ⟨⟨M, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hMmemO, hdet⟩⟩, ?_⟩
    apply WithLp.ofLp_injective (p := 2)
    change M.mulVec (x : E3).ofLp = (y : E3).ofLp
    rw [hMvec, hfx]
  · have hdet_neg : M.det = -1 := by
      have hfactor : (M.det - 1) * (M.det + 1) = 0 := by nlinarith
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hfactor with h | h
      · exact absurd (sub_eq_zero.mp h) hdet
      · linarith
    let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have he_ne : (1 : Fin 3) ≠ 2 := by decide
    have he0 : e 0 = 0 := by
      show Equiv.swap (1 : Fin 3) 2 0 = 0; decide
    have he0' : e.symm 0 = 0 := by
      show (Equiv.swap (1 : Fin 3) 2).symm 0 = 0; decide
    let b_y' := b_y.reindex e
    have hb_y'0 : b_y' 0 = (y : E3) := by
      rw [show b_y' 0 = b_y (e.symm 0) from OrthonormalBasis.reindex_apply _ _ _]
      rw [he0', hb_y]
    let g : E3 ≃ₗᵢ[ℝ] E3 := b_y.repr.trans b_y'.repr.symm
    let f' : E3 ≃ₗᵢ[ℝ] E3 := f.trans g
    have hf'x : f' (x : E3) = (y : E3) := by
      have h : f' (b_x 0) = b_y' 0 := by
        simp [f', f, g, b_y']
      rw [hb_x, hb_y'0] at h; exact h
    let M' := matOf f'
    have hM'vec := matOf_mulVec f'
    have hM'orth := matOf_orth f'
    have hM'trans : M'ᵀ * M' = 1 := by
      have hstar : star M' = M'ᵀ := by simp [Matrix.star_eq_conjTranspose, M']
      rw [hstar] at hM'orth; exact hM'orth
    have hM'memO : M' ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      (Matrix.mem_orthogonalGroup_iff' (n := Fin 3) (R := ℝ)).mpr hM'trans
    have hdetg : LinearMap.det g.toLinearMap = -1 := by
      rw [← LinearMap.det_toMatrix b_y.toBasis g.toLinearMap]
      rw [toMatrix_perm_isometry b_y e]
      rw [Matrix.det_permutation]
      simp [e, Equiv.Perm.sign_swap he_ne]
    have hdetM' : M'.det = 1 := by
      rw [det_matOf f']
      have hcomp : f'.toLinearMap = g.toLinearMap * f.toLinearMap := by
        rw [Module.End.mul_eq_comp]; rfl
      rw [hcomp]
      let b := EuclideanSpace.basisFun (Fin 3) ℝ
      rw [← LinearMap.det_toMatrix b.toBasis (g.toLinearMap * f.toLinearMap)]
      rw [LinearMap.toMatrix_mul]
      rw [Matrix.det_mul]
      have h1 : (LinearMap.toMatrix b.toBasis b.toBasis g.toLinearMap).det = -1 := by
        rw [LinearMap.det_toMatrix b.toBasis g.toLinearMap]; exact hdetg
      have h2 : (LinearMap.toMatrix b.toBasis b.toBasis f.toLinearMap).det = M.det := by
        rw [LinearMap.det_toMatrix b.toBasis f.toLinearMap]
        simp [M, det_matOf]
      rw [h1, h2, hdet_neg]
      norm_num
    refine ⟨⟨M', Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hM'memO, hdetM'⟩⟩, ?_⟩
    apply WithLp.ofLp_injective (p := 2)
    change M'.mulVec (x : E3).ofLp = (y : E3).ofLp
    rw [hM'vec, hf'x]

lemma exists_smul_eq_SO3_sphere (x y : S2) : ∃ A : SO3, A • x = y := by
  obtain ⟨A, hA⟩ := exists_smul_eq_SO3 x y
  refine ⟨A, Subtype.ext hA⟩

instance : IsPretransitive SO3 S2 := ⟨exists_smul_eq_SO3_sphere⟩

theorem haarPushforward_eq_normToSphere' :
    Measure.map (fun g : SO3 => g • e3) (haarProb SO3) = normToSphere :=
  haarPushforward_eq_normToSphere exists_smul_eq_SO3_sphere

theorem quotientMeasure_transports_to_normToSphere' :
    Measure.map quotMap (CompactGroupCNN.Compact.quotientMeasure (haarProb SO3) stab) =
      normToSphere :=
  quotientMeasure_transports_to_normToSphere exists_smul_eq_SO3_sphere

theorem sphere_eq_SO3_quotient_stab : Nonempty ((SO3 ⧸ stab) ≃ S2) :=
  ⟨quotEquiv exists_smul_eq_SO3_sphere⟩

instance : IsClosed (stab : Set SO3) := by
  have hφ : Continuous (fun g : SO3 => g • e3) := continuous_id.smul continuous_const
  have hset : (stab : Set SO3) = (fun g : SO3 => g • e3) ⁻¹' {e3} := by
    ext g; simp [stab, MulAction.mem_stabilizer_iff]
  rw [hset]
  exact isClosed_singleton.preimage hφ

lemma continuous_quotMap : Continuous quotMap := by
  rw [← (QuotientGroup.isOpenQuotientMap_mk (N := stab)).continuous_comp_iff]
  have h : (quotMap ∘ (QuotientGroup.mk : SO3 → SO3 ⧸ stab)) = (fun g : SO3 => g • e3) := by
    funext g; simp [quotMap, MulAction.ofQuotientStabilizer_mk, Function.comp_apply]
  rw [h]
  exact continuous_id.smul continuous_const

lemma isHomeomorph_quotMap (h_trans : ∀ x y : S2, ∃ A : SO3, A • x = y) : IsHomeomorph quotMap :=
  (isHomeomorph_iff_continuous_bijective (f := quotMap)).mpr
    ⟨continuous_quotMap, quotMap_bijective h_trans⟩

noncomputable def quotHomeomorph (h_trans : ∀ x y : S2, ∃ A : SO3, A • x = y) :
    (SO3 ⧸ stab) ≃ₜ S2 :=
  IsHomeomorph.homeomorph quotMap (isHomeomorph_quotMap h_trans)

lemma quotHomeomorph_apply (h_trans : ∀ x y : S2, ∃ A : SO3, A • x = y) (q : SO3 ⧸ stab) :
    quotHomeomorph h_trans q = quotMap q := rfl

noncomputable def quotMeasurableEquiv (h_trans : ∀ x y : S2, ∃ A : SO3, A • x = y) :
    (SO3 ⧸ stab) ≃ᵐ S2 :=
  (quotHomeomorph h_trans).toMeasurableEquiv

lemma quotMeasurableEquiv_apply (h_trans : ∀ x y : S2, ∃ A : SO3, A • x = y) (q : SO3 ⧸ stab) :
    quotMeasurableEquiv h_trans q = quotMap q := by
  simp [quotMeasurableEquiv, quotHomeomorph, Homeomorph.toMeasurableEquiv]

lemma measurePreserving_quotMeasurableEquiv (h_trans : ∀ x y : S2, ∃ A : SO3, A • x = y) :
    MeasurePreserving (quotMeasurableEquiv h_trans)
      (CompactGroupCNN.Compact.quotientMeasure (haarProb SO3) stab) normToSphere := by
  refine ⟨(quotMeasurableEquiv h_trans).measurable, ?_⟩
  have hfun : (quotMeasurableEquiv h_trans : (SO3 ⧸ stab) → S2) = quotMap := by
    funext q; exact quotMeasurableEquiv_apply h_trans q
  rw [hfun]
  exact quotientMeasure_transports_to_normToSphere h_trans

lemma quotMeasurableEquiv_smul (h_trans : ∀ x y : S2, ∃ A : SO3, A • x = y)
    (g : SO3) (q : SO3 ⧸ stab) :
    quotMeasurableEquiv h_trans (g • q) = g • quotMeasurableEquiv h_trans q := by
  rw [quotMeasurableEquiv_apply, quotMeasurableEquiv_apply]
  exact MulAction.ofQuotientStabilizer_smul SO3 e3 g q

lemma quotMeasurableEquiv_apply' (q : SO3 ⧸ stab) :
    quotMeasurableEquiv exists_smul_eq_SO3_sphere q = quotMap q :=
  quotMeasurableEquiv_apply exists_smul_eq_SO3_sphere q

theorem measurePreserving_quotMeasurableEquiv' :
    MeasurePreserving (quotMeasurableEquiv exists_smul_eq_SO3_sphere)
      (CompactGroupCNN.Compact.quotientMeasure (haarProb SO3) stab) normToSphere :=
  measurePreserving_quotMeasurableEquiv exists_smul_eq_SO3_sphere

lemma quotMeasurableEquiv_symm_measurable (h_trans : ∀ x y : S2, ∃ A : SO3, A • x = y) :
    Measurable (quotMeasurableEquiv h_trans).symm :=
  (quotMeasurableEquiv h_trans).measurable_invFun

noncomputable def quotEquivariantMeasurableEquiv (h_trans : ∀ x y : S2, ∃ A : SO3, A • x = y) :
    EquivariantMeasurableEquiv SO3 (SO3 ⧸ stab) S2
      (CompactGroupCNN.Compact.quotientMeasure (haarProb SO3) stab) normToSphere where
  toMeasurableEquiv := quotMeasurableEquiv h_trans
  map_smul' := quotMeasurableEquiv_smul h_trans
  measurePreserving' := measurePreserving_quotMeasurableEquiv h_trans

noncomputable def quotEquivariantMeasurableEquiv' :
    EquivariantMeasurableEquiv SO3 (SO3 ⧸ stab) S2
      (CompactGroupCNN.Compact.quotientMeasure (haarProb SO3) stab) normToSphere :=
  quotEquivariantMeasurableEquiv exists_smul_eq_SO3_sphere

@[simp] lemma quotEquivariantMeasurableEquiv'_apply (q : SO3 ⧸ stab) :
    quotEquivariantMeasurableEquiv'.toMeasurableEquiv q = quotMap q := by
  change quotMeasurableEquiv exists_smul_eq_SO3_sphere q = quotMap q
  rw [quotMeasurableEquiv_apply']

@[simp] lemma quotEquivariantMeasurableEquiv'_apply_mk (u : SO3) :
    quotEquivariantMeasurableEquiv'.toMeasurableEquiv (QuotientGroup.mk u) = u • e3 := by
  change quotMeasurableEquiv exists_smul_eq_SO3_sphere (QuotientGroup.mk u) = u • e3
  rw [quotMeasurableEquiv_apply', quotMap, MulAction.ofQuotientStabilizer_mk]

theorem sphere_hs_converse_convolution
    (T : Lp ℂ 2 normToSphere →L[ℂ] Lp ℂ 2 normToSphere)
    (hHS : schattenGauge 2 T < ∞)
    (hEquiv : ∀ (g : SO3) (f : Lp ℂ 2 normToSphere),
      T (lpTranslate normToSphere g f) = lpTranslate normToSphere g (T f)) :
    ∃ χ : SO3 → ℂ,
      MemLp χ 2 (haarProb SO3) ∧
      (∀ h : stab, ∀ᵐ w ∂(haarProb SO3), χ ((h : SO3) * w) = χ w) ∧
      (∀ k : stab, ∀ᵐ w ∂(haarProb SO3), χ (w * (k : SO3)) = χ w) ∧
      ∀ f : Lp ℂ 2 normToSphere,
        (fun u : SO3 => (T f : S2 → ℂ) (u • e3)) =ᵐ[haarProb SO3]
          fun u => CompactGroupCNN.Compact.convolution (haarProb SO3)
            (fun q => (f : S2 → ℂ) (quotMap q)) χ u := by
  rcases homogeneous_hs_converse_convolution (G := SO3) (X := S2) (Y := S2)
      stab stab normToSphere normToSphere
      quotEquivariantMeasurableEquiv' quotEquivariantMeasurableEquiv'
      T hHS hEquiv with ⟨χ, hχ_mem, hχ_left, hχ_right, hconv⟩
  refine ⟨χ, hχ_mem, hχ_left, hχ_right, fun f => ?_⟩
  have hkernel : (fun q => (f : S2 → ℂ) (quotEquivariantMeasurableEquiv'.toMeasurableEquiv q)) =
      (fun q => (f : S2 → ℂ) (quotMap q)) := by
    funext q; rw [quotEquivariantMeasurableEquiv'_apply]
  filter_upwards [hconv f] with u hu
  rw [quotEquivariantMeasurableEquiv'_apply_mk, hkernel] at hu
  exact hu

end CompactGroupCNN.Homogeneous.Sphere
