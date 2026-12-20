module

public import Mathlib
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Compact.RegularRepresentation
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import CompactGroupCNN.Core.Basic
public import CompactGroupCNN.Compact.InvariantDescent

@[expose] public section

namespace CompactGroupCNN.Compact

open MeasureTheory TauCeti
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] [MeasurableInv G]

noncomputable section

/-! ### Additional measurable instances for the diagonal action on `G × G` -/

/-- The diagonal (product) action of `G` on `G × G` is jointly measurable
when multiplication on `G` is jointly measurable. -/
instance measurableSMul₂_prod : MeasurableSMul₂ G (G × G) := by
  refine ⟨?h⟩
  have h : (Function.uncurry fun (g : G) (p : G × G) => g • p) =
      fun (z : G × (G × G)) => (z.1 * z.2.1, z.1 * z.2.2) := by
    ext ⟨g, p⟩ <;> rcases p with ⟨x, y⟩ <;> simp
  rw [h]
  refine Measurable.prodMk ?_ ?_
  · have h1 : Measurable (fun (z : G × (G × G)) => z.1) := measurable_fst
    have h2 : Measurable (fun (z : G × (G × G)) => z.2.1) := measurable_fst.comp measurable_snd
    exact h1.mul h2
  · have h1 : Measurable (fun (z : G × (G × G)) => z.1) := measurable_fst
    have h2 : Measurable (fun (z : G × (G × G)) => z.2.2) := measurable_snd.comp measurable_snd
    exact h1.mul h2

/-! ### Measure-preserving maps on `G × G` -/

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- The map `(x, y) ↦ (x, g * y)` preserves `μ.prod μ`. -/
theorem measurePreserving_prod_map_id_mulLeft (g : G) :
    MeasurePreserving (Prod.map id (fun y : G => g * y))
      ((haarProb G).prod (haarProb G)) ((haarProb G).prod (haarProb G)) :=
  (MeasurePreserving.id (haarProb G)).prod (measurePreserving_mul_left (haarProb G) g)

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- The map `(x, y) ↦ (g⁻¹ * x, y)` preserves `μ.prod μ`. -/
theorem measurePreserving_prod_map_mulLeft_inv_id (g : G) :
    MeasurePreserving (Prod.map (fun x : G => g⁻¹ * x) id)
      ((haarProb G).prod (haarProb G)) ((haarProb G).prod (haarProb G)) :=
  (measurePreserving_mul_left (haarProb G) g⁻¹).prod (MeasurePreserving.id (haarProb G))

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- The map `(x, y) ↦ (g * x, y)` preserves `μ.prod μ`. -/
theorem measurePreserving_prod_map_mulLeft_id (g : G) :
    MeasurePreserving (Prod.map (fun x : G => g * x) id)
      ((haarProb G).prod (haarProb G)) ((haarProb G).prod (haarProb G)) :=
  (measurePreserving_mul_left (haarProb G) g).prod (MeasurePreserving.id (haarProb G))

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- The diagonal left-translation map `(x, y) ↦ (g * x, g * y)` preserves `μ.prod μ`. -/
theorem measurePreserving_diag_mulLeft (g : G) :
    MeasurePreserving (fun p : G × G => (g * p.1, g * p.2))
      ((haarProb G).prod (haarProb G)) ((haarProb G).prod (haarProb G)) :=
  (measurePreserving_mul_left (haarProb G) g).prod (measurePreserving_mul_left (haarProb G) g)

/-! ### Kernel of `T ∘ λ(g)` and `λ(g) ∘ T` -/

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- The kernel of `integralOperatorL2 μ μ K ∘ λ(g)` is `K` composed with `(x, y) ↦ (x, g * y)`. -/
theorem integralOperatorL2_comp_leftRegularLp (K : Lp ℂ 2 ((haarProb G).prod (haarProb G))) (g : G) :
    integralOperatorL2 (haarProb G) (haarProb G) K ∘L (leftRegularLp ℂ G g) =
    integralOperatorL2 (haarProb G) (haarProb G)
      (Lp.compMeasurePreserving (Prod.map id (fun y : G => g * y))
        (measurePreserving_prod_map_id_mulLeft g) K) := by
  set φ := Prod.map id (fun y : G => g * y) with hφ
  set hφmp := measurePreserving_prod_map_id_mulLeft g with hhφmp
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  have hLHS : ((integralOperatorL2 (haarProb G) (haarProb G) K ∘L (leftRegularLp ℂ G g)) f : G → ℂ) =ᵐ[haarProb G]
      fun x => ∫ y, K (x, g * y) * f y ∂(haarProb G) := by
    calc
      ((integralOperatorL2 (haarProb G) (haarProb G) K ∘L (leftRegularLp ℂ G g)) f : G → ℂ) =
          (integralOperatorL2 (haarProb G) (haarProb G) K ((leftRegularLp ℂ G g) f) : G → ℂ) := rfl
      _ =ᵐ[haarProb G] fun x => ∫ z, K (x, z) * ((leftRegularLp ℂ G g) f) z ∂(haarProb G) :=
        coeFn_integralOperatorL2 K _
      _ =ᵐ[haarProb G] fun x => ∫ z, K (x, z) * f (g⁻¹ * z) ∂(haarProb G) := by
        refine ae_of_all _ fun x => integral_congr_ae ?_
        filter_upwards [coeFn_leftRegularLp (𝕜 := ℂ) g f] with z hz
        rw [hz]
      _ = fun x => ∫ y, K (x, g * y) * f y ∂(haarProb G) := by
        refine funext fun x => ?_
        calc
          ∫ z, K (x, z) * f (g⁻¹ * z) ∂(haarProb G) =
              ∫ y, (fun z => K (x, z) * f (g⁻¹ * z)) (g * y) ∂(haarProb G) := by
            rw [integral_mul_left_eq_self (fun z => K (x, z) * f (g⁻¹ * z)) g]
          _ = ∫ y, K (x, g * y) * f (g⁻¹ * (g * y)) ∂(haarProb G) := rfl
          _ = ∫ y, K (x, g * y) * f y ∂(haarProb G) := by
            refine integral_congr_ae (ae_of_all (haarProb G) fun y => ?_)
            simp
      _ =ᵐ[haarProb G] fun x => ∫ y, K (x, g * y) * f y ∂(haarProb G) := by rfl
  have hRHS : (integralOperatorL2 (haarProb G) (haarProb G) (Lp.compMeasurePreserving φ hφmp K) f : G → ℂ) =ᵐ[haarProb G]
      fun x => ∫ y, K (x, g * y) * f y ∂(haarProb G) := by
    have hprod : (Lp.compMeasurePreserving φ hφmp K : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)]
        (K : G × G → ℂ) ∘ φ :=
      Lp.coeFn_compMeasurePreserving K hφmp
    have hae_prod : ∀ᵐ x ∂(haarProb G), ∀ᵐ y ∂(haarProb G),
        (Lp.compMeasurePreserving φ hφmp K : G × G → ℂ) (x, y) = K (x, g * y) := by
      refine (Measure.ae_ae_of_ae_prod hprod).mono fun x hx => ?_
      refine hx.mono fun y hy => ?_
      simpa [φ, hφ, Function.comp_apply] using hy
    calc
      (integralOperatorL2 (haarProb G) (haarProb G) (Lp.compMeasurePreserving φ hφmp K) f : G → ℂ) =ᵐ[haarProb G]
          fun x => ∫ y, (Lp.compMeasurePreserving φ hφmp K) (x, y) * f y ∂(haarProb G) :=
        coeFn_integralOperatorL2 _ _
      _ =ᵐ[haarProb G] fun x => ∫ y, K (x, g * y) * f y ∂(haarProb G) := by
        filter_upwards [hae_prod] with x hx
        refine integral_congr_ae ?_
        filter_upwards [hx] with y hy
        rw [hy]
  exact hLHS.trans hRHS.symm

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- The kernel of `λ(g) ∘ integralOperatorL2 μ μ K` is `K` composed with `(x, y) ↦ (g⁻¹ * x, y)`. -/
theorem integralOperatorL2_leftRegularLp_comp (K : Lp ℂ 2 ((haarProb G).prod (haarProb G))) (g : G) :
    (leftRegularLp ℂ G g) ∘L integralOperatorL2 (haarProb G) (haarProb G) K =
    integralOperatorL2 (haarProb G) (haarProb G)
      (Lp.compMeasurePreserving (Prod.map (fun x : G => g⁻¹ * x) id)
        (measurePreserving_prod_map_mulLeft_inv_id g) K) := by
  set ψ := Prod.map (fun x : G => g⁻¹ * x) id with hψ
  set hψmp := measurePreserving_prod_map_mulLeft_inv_id g with hhψmp
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  have hLHS : (((leftRegularLp ℂ G g) ∘L integralOperatorL2 (haarProb G) (haarProb G) K) f : G → ℂ) =ᵐ[haarProb G]
      fun x => ∫ y, K (g⁻¹ * x, y) * f y ∂(haarProb G) := by
    calc
      (((leftRegularLp ℂ G g) ∘L integralOperatorL2 (haarProb G) (haarProb G) K) f : G → ℂ) =
          ((leftRegularLp ℂ G g) (integralOperatorL2 (haarProb G) (haarProb G) K f) : G → ℂ) := rfl
      _ =ᵐ[haarProb G] fun x => (integralOperatorL2 (haarProb G) (haarProb G) K f) (g⁻¹ * x) :=
        coeFn_leftRegularLp (𝕜 := ℂ) g _
      _ =ᵐ[haarProb G] fun x => (∫ y, K (g⁻¹ * x, y) * f y ∂(haarProb G)) := by
        have h := coeFn_integralOperatorL2 K f
        have hcomp := (measurePreserving_mul_left (haarProb G) g⁻¹).quasiMeasurePreserving.ae_eq_comp h
        refine hcomp.trans ?_
        refine ae_of_all _ fun x => ?_
        rfl
      _ =ᵐ[haarProb G] fun x => ∫ y, K (g⁻¹ * x, y) * f y ∂(haarProb G) := by rfl
  have hRHS : (integralOperatorL2 (haarProb G) (haarProb G) (Lp.compMeasurePreserving ψ hψmp K) f : G → ℂ) =ᵐ[haarProb G]
      fun x => ∫ y, K (g⁻¹ * x, y) * f y ∂(haarProb G) := by
    have hprod : (Lp.compMeasurePreserving ψ hψmp K : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)]
        (K : G × G → ℂ) ∘ ψ :=
      Lp.coeFn_compMeasurePreserving K hψmp
    have hae_prod : ∀ᵐ x ∂(haarProb G), ∀ᵐ y ∂(haarProb G),
        (Lp.compMeasurePreserving ψ hψmp K : G × G → ℂ) (x, y) = K (g⁻¹ * x, y) := by
      refine (Measure.ae_ae_of_ae_prod hprod).mono fun x hx => ?_
      refine hx.mono fun y hy => ?_
      simpa [ψ, hψ, Function.comp_apply] using hy
    calc
      (integralOperatorL2 (haarProb G) (haarProb G) (Lp.compMeasurePreserving ψ hψmp K) f : G → ℂ) =ᵐ[haarProb G]
          fun x => ∫ y, (Lp.compMeasurePreserving ψ hψmp K) (x, y) * f y ∂(haarProb G) :=
        coeFn_integralOperatorL2 _ _
      _ =ᵐ[haarProb G] fun x => ∫ y, K (g⁻¹ * x, y) * f y ∂(haarProb G) := by
        filter_upwards [hae_prod] with x hx
        refine integral_congr_ae ?_
        filter_upwards [hx] with y hy
        rw [hy]
  exact hLHS.trans hRHS.symm

/-! ### Diagonal invariance from equivariance -/

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- If `T` is a Hilbert–Schmidt operator on `L²(G)` commuting with left translations,
then its kernel `K` is diagonally invariant: `K(g*x, g*y) = K(x, y)` as L² classes. -/
theorem kernel_diagonal_invariant (T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G))
    (hHS : schattenGauge 2 T < ∞)
    (hEquiv : ∀ g : G, T ∘L (leftRegularLp ℂ G g) = (leftRegularLp ℂ G g) ∘L T) :
    ∃ K : Lp ℂ 2 ((haarProb G).prod (haarProb G)),
      integralOperatorL2 (haarProb G) (haarProb G) K = T ∧
      ∀ g : G, Lp.compMeasurePreserving (fun p : G × G => (g * p.1, g * p.2))
        (measurePreserving_diag_mulLeft g) K = K := by
  rcases (exists_integralOperatorL2_eq_iff (μ := haarProb G) (ν := haarProb G) (𝕜 := ℂ)).mpr hHS with ⟨K, hK⟩
  refine ⟨K, hK, fun g => ?_⟩
  set φ₁ := Prod.map id (fun y : G => g * y) with hφ₁
  set hφ₁mp := measurePreserving_prod_map_id_mulLeft g with hhφ₁mp
  set φ₂ := Prod.map (fun x : G => g⁻¹ * x) id with hφ₂
  set hφ₂mp := measurePreserving_prod_map_mulLeft_inv_id g with hhφ₂mp
  set K₁ := Lp.compMeasurePreserving φ₁ hφ₁mp K with hK₁
  set K₂ := Lp.compMeasurePreserving φ₂ hφ₂mp K with hK₂
  have hKerEq : K₁ = K₂ := by
    apply integralOperatorL2_injective (μ := haarProb G) (ν := haarProb G) (𝕜 := ℂ)
    calc
      integralOperatorL2 (haarProb G) (haarProb G) K₁ =
          integralOperatorL2 (haarProb G) (haarProb G) K ∘L (leftRegularLp ℂ G g) := by
        rw [hK₁, integralOperatorL2_comp_leftRegularLp K g]
      _ = T ∘L (leftRegularLp ℂ G g) := by rw [hK]
      _ = (leftRegularLp ℂ G g) ∘L T := hEquiv g
      _ = (leftRegularLp ℂ G g) ∘L integralOperatorL2 (haarProb G) (haarProb G) K := by rw [hK]
      _ = integralOperatorL2 (haarProb G) (haarProb G) K₂ := by
        rw [hK₂, integralOperatorL2_leftRegularLp_comp K g]
  have hKerEq_ae : (K₁ : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)] (K₂ : G × G → ℂ) :=
    Lp.ext_iff.mp hKerEq
  have hK₁_rep : (K₁ : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)] (K : G × G → ℂ) ∘ φ₁ :=
    Lp.coeFn_compMeasurePreserving K hφ₁mp
  have hK₂_rep : (K₂ : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)] (K : G × G → ℂ) ∘ φ₂ :=
    Lp.coeFn_compMeasurePreserving K hφ₂mp
  have hK_phi_eq : ((K : G × G → ℂ) ∘ φ₁) =ᵐ[(haarProb G).prod (haarProb G)] ((K : G × G → ℂ) ∘ φ₂) := by
    refine (hK₁_rep.symm.trans hKerEq_ae).trans hK₂_rep
  set Φ := Prod.map (fun x : G => g * x) id with hΦ
  set hΦmp := measurePreserving_prod_map_mulLeft_id g with hhΦmp
  have hcomp_ae : (((K : G × G → ℂ) ∘ φ₁) ∘ Φ) =ᵐ[(haarProb G).prod (haarProb G)]
      (((K : G × G → ℂ) ∘ φ₂) ∘ Φ) :=
    hΦmp.quasiMeasurePreserving.ae_eq_comp hK_phi_eq
  have h_phi1_Φ : φ₁ ∘ Φ = fun p : G × G => (g * p.1, g * p.2) := by
    ext ⟨x, y⟩ <;> simp [φ₁, Φ, Prod.map]
  have h_phi2_Φ : φ₂ ∘ Φ = id := by
    ext ⟨x, y⟩ <;> simp [φ₂, Φ, Prod.map]
  have h_diag_ae : ((K : G × G → ℂ) ∘ (fun p : G × G => (g * p.1, g * p.2))) =ᵐ[(haarProb G).prod (haarProb G)]
      (K : G × G → ℂ) := by
    simpa [Function.comp_assoc, h_phi1_Φ, h_phi2_Φ] using hcomp_ae
  set δ := fun p : G × G => (g * p.1, g * p.2) with hδ
  set hδmp := measurePreserving_diag_mulLeft g with hhδmp
  have hLHS_rep : (Lp.compMeasurePreserving δ hδmp K : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)]
      (K : G × G → ℂ) ∘ δ :=
    Lp.coeFn_compMeasurePreserving K hδmp
  have h_final_ae : (Lp.compMeasurePreserving δ hδmp K : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)]
      (K : G × G → ℂ) :=
    hLHS_rep.trans h_diag_ae
  exact Lp.ext h_final_ae

/-! ### Final convolution assembly via invariant descent -/

/-- **Group-case Hilbert–Schmidt converse.** Let `G` be a compact group with normalized Haar
measure `haarProb G` and jointly measurable multiplication. If `T : L²(G) →L[ℂ] L²(G)` is
Hilbert–Schmidt (`schattenGauge 2 T < ∞`) and commutes with the left regular representation
(`T ∘ λ(g) = λ(g) ∘ T` for all `g`), then there exists an L² filter `χ : G → ℂ` such that
`T` is the integral operator of the kernel `(x, y) ↦ χ (y⁻¹ * x)`. -/
theorem group_hs_converse (T : Lp ℂ 2 (haarProb G) →L[ℂ] Lp ℂ 2 (haarProb G))
    (hHS : schattenGauge 2 T < ∞)
    (hEquiv : ∀ g : G, T ∘L (leftRegularLp ℂ G g) = (leftRegularLp ℂ G g) ∘L T) :
    ∃ χ : G → ℂ, MemLp χ 2 (haarProb G) ∧
      IsKernelOperatorL2 T (fun p : G × G => χ (p.2⁻¹ * p.1)) := by
  rcases kernel_diagonal_invariant T hHS hEquiv with ⟨K, hK, hK_inv⟩
  set q : G × G → G := fun p => p.2⁻¹ * p.1 with hq_def
  set s : G → G × G := fun w => (w, 1) with hs_def
  have hμ_action : ∀ g : G, MeasurePreserving (fun p : G × G => (g * p.1, g * p.2))
      ((haarProb G).prod (haarProb G)) ((haarProb G).prod (haarProb G)) :=
    fun g => measurePreserving_diag_mulLeft g
  have hK_inv_ae : ∀ g : G, (fun p : G × G => (K : G × G → ℂ) (g • p)) =ᵐ[(haarProb G).prod (haarProb G)]
      (K : G × G → ℂ) := by
    intro g
    have h_eq_lp := hK_inv g
    have h_ae := Lp.ext_iff.mp h_eq_lp
    have h_rep : (Lp.compMeasurePreserving (fun p : G × G => (g * p.1, g * p.2))
        (measurePreserving_diag_mulLeft g) K : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)]
        (K : G × G → ℂ) ∘ (fun p : G × G => (g * p.1, g * p.2)) :=
      Lp.coeFn_compMeasurePreserving K (measurePreserving_diag_mulLeft g)
    exact h_rep.symm.trans h_ae
  have hq_meas : Measurable q := by
    unfold q
    exact (measurable_snd.inv.mul measurable_fst)
  have hs_meas : Measurable s := by
    unfold s
    exact measurable_id.prodMk measurable_const
  have hqs : ∀ y, q (s y) = y := by
    intro y; simp [q, s]
  have horbit : ∀ x : G × G, ∃ g : G, g • s (q x) = x := by
    intro ⟨x, y⟩
    refine ⟨y, ?_⟩
    simp [q, s, Prod.smul_mk]
  have hq_mp : MeasurePreserving q ((haarProb G).prod (haarProb G)) (haarProb G) := by
    have hswap := measurePreserving_prod_inv_mul_swap (haarProb G) (haarProb G)
    have hsnd := measurePreserving_snd (μ := haarProb G) (ν := haarProb G)
    have hcomp := hsnd.comp hswap
    simpa [q, hq_def, Function.comp_def] using hcomp
  rcases invariant_lp_descent (P := (haarProb G).prod (haarProb G)) (hμ := hμ_action) (f := K)
    (hf_inv := hK_inv_ae) (q := q) (hq := hq_meas) (s := s) (hs := hs_meas)
    (_hqs := hqs) (horbit := horbit) with
    ⟨χ, hχ_sm, hχ_mem, hK_eq⟩
  have hχ_mem' : MemLp χ 2 (haarProb G) := by
    rw [hq_mp.map_eq] at hχ_mem
    exact hχ_mem
  have h_kernel : IsKernelOperatorL2 T (fun p : G × G => χ (p.2⁻¹ * p.1)) := by
    have hTK : IsKernelOperatorL2 T (K : G × G → ℂ) := by
      rw [← hK]
      exact isKernelOperatorL2_integralOperatorL2 K
    have hK_eq' : (K : G × G → ℂ) =ᵐ[(haarProb G).prod (haarProb G)]
        (fun p : G × G => χ (p.2⁻¹ * p.1)) := by
      simpa [q, hq_def, Function.comp_def] using hK_eq
    exact hTK.congr_kernel hK_eq'
  exact ⟨χ, hχ_mem', h_kernel⟩

end

end CompactGroupCNN.Compact
