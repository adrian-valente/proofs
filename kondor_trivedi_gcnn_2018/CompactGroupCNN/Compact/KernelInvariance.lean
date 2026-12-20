module

public import Mathlib
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Basic

@[expose] public section

namespace CompactGroupCNN.Compact

open MeasureTheory TauCeti
open scoped ENNReal

variable {G α β : Type*} [Group G] [MeasurableSpace α] [MeasurableSpace β]
  [MulAction G α] [MulAction G β]
  [MeasurableConstSMul G β]
  {μ : Measure α} {ν : Measure β}
  [SigmaFinite μ] [SigmaFinite ν]

noncomputable section

/-! ### The unitary representations on L² induced by the group action -/

/-- The action of `g : G` on `L²(ν)` by precomposition with `g⁻¹ • ·`. -/
def U (hν : ∀ g : G, MeasurePreserving (g • ·) ν ν) (g : G) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (Lp.compMeasurePreservingₗᵢ ℂ (g⁻¹ • ·) (hν g⁻¹)).toContinuousLinearMap

/-- The action of `g : G` on `L²(μ)` by precomposition with `g⁻¹ • ·`. -/
def V (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ) (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (g⁻¹ • ·) (hμ g⁻¹)).toContinuousLinearMap

omit [MeasurableConstSMul G β] [SigmaFinite ν] in
@[simp]
theorem U_coeFn (hν : ∀ g : G, MeasurePreserving (g • ·) ν ν) (g : G) (f : Lp ℂ 2 ν) :
    (U hν g f : β → ℂ) =ᵐ[ν] (f : β → ℂ) ∘ (g⁻¹ • ·) := by
  simpa [U] using Lp.coeFn_compMeasurePreserving f (hν g⁻¹)

omit [SigmaFinite μ] in
@[simp]
theorem V_coeFn (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ) (g : G) (f : Lp ℂ 2 μ) :
    (V hμ g f : α → ℂ) =ᵐ[μ] (f : α → ℂ) ∘ (g⁻¹ • ·) := by
  simpa [V] using Lp.coeFn_compMeasurePreserving f (hμ g⁻¹)

/-! ### The main kernel diagonal invariance lemma -/

/-- **Diagonal kernel invariance.** Let `G` act measurably on `α` (with measure `μ`) and `β`
(with measure `ν`), both actions preserving the respective measures. Let `T : L²(ν) → L²(μ)` be a
bounded operator equivariant with respect to the induced actions `U` on `L²(ν)` and `V` on `L²(μ)`.
If `T` is the integral operator of a square-integrable kernel `K : α × β → ℂ`, then `K` is
invariant under the diagonal action of `G` almost everywhere. -/
theorem kernel_diagonal_invariance
    (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ)
    (hν : ∀ g : G, MeasurePreserving (g • ·) ν ν)
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ g f, T (U hν g f) = V hμ g (T f))
    (K : α × β → ℂ)
    (hk : MemLp K 2 (μ.prod ν))
    (hK : IsKernelOperatorL2 T K)
    (g : G) :
    K =ᵐ[μ.prod ν] fun p => K (g • p.1, g • p.2) := by
  set K_g : α × β → ℂ := fun p => K (g • p.1, g • p.2) with hK_g_def
  have hKp_mem : MemLp K_g 2 (μ.prod ν) := by
    have h_prod_mp : MeasurePreserving (Prod.map (g • ·) (g • ·)) (μ.prod ν) (μ.prod ν) :=
      (hμ g).prod (hν g)
    have h_eq : K_g = K ∘ (Prod.map (g • ·) (g • ·)) := by
      ext p; simp [K_g, Prod.map]
    rw [h_eq]
    exact hk.comp_measurePreserving h_prod_mp
  have hK_g_kernel : IsKernelOperatorL2 T K_g := by
    rw [isKernelOperatorL2_def]
    intro f
    have hK' := (isKernelOperatorL2_def.mp hK)
    have h_eq1 : (T (U hν g f) : α → ℂ) =ᵐ[μ] (T f : α → ℂ) ∘ (g⁻¹ • ·) := by
      have h_coeFn_ae : (T (U hν g f) : α → ℂ) =ᵐ[μ] (V hμ g (T f) : α → ℂ) := by
        have hLp := hT g f
        exact Lp.ext_iff.mp hLp
      refine h_coeFn_ae.trans ?_
      simp [V_coeFn hμ g (T f)]
    have h_kernel1 : (T (U hν g f) : α → ℂ) =ᵐ[μ]
        fun x => ∫ y, K (x, y) * (U hν g f : β → ℂ) y ∂ν :=
      hK' (U hν g f)
    have hU_ae : (U hν g f : β → ℂ) =ᵐ[ν] (f : β → ℂ) ∘ (g⁻¹ • ·) :=
      U_coeFn hν g f
    have h_eq2 : (T f : α → ℂ) ∘ (g⁻¹ • ·) =ᵐ[μ]
        fun x => ∫ y, K (x, y) * ((f : β → ℂ) ∘ (g⁻¹ • ·)) y ∂ν := by
      refine h_eq1.symm.trans ?_
      refine h_kernel1.trans ?_
      refine ae_of_all μ fun x => integral_congr_ae ?_
      filter_upwards [hU_ae] with y hy
      simp [hy]
    have h_eq3 : (T f : α → ℂ) =ᵐ[μ]
        fun x => ∫ y, K (g • x, y) * ((f : β → ℂ) ∘ (g⁻¹ • ·)) y ∂ν := by
      have h_pullback := (hμ g).quasiMeasurePreserving.ae_eq_comp h_eq2
      simpa [Function.comp_def, smul_smul, inv_smul_smul] using h_pullback
    have h_eq4 : (fun x => ∫ y, K (g • x, y) * ((f : β → ℂ) ∘ (g⁻¹ • ·)) y ∂ν) =ᵐ[μ]
        fun x => ∫ z, K (g • x, g • z) * (f : β → ℂ) z ∂ν := by
      refine ae_of_all μ fun x => ?_
      simp only []
      set F : β → ℂ := fun y => K (g • x, y) * ((f : β → ℂ) ∘ (g⁻¹ • ·)) y with hF_def
      have h_change : ∫ y, F y ∂ν = ∫ z, F (g • z) ∂ν := by
        rw [(hν g).integral_comp (measurableEmbedding_const_smul g) F]
      rw [h_change]
      refine integral_congr_ae (ae_of_all ν fun z => ?_)
      simp [F, smul_smul]
    refine h_eq3.trans (h_eq4.trans ?_)
    refine ae_of_all μ fun x => ?_
    simp [K_g]
  exact hK.ae_eq_of_memLp hK_g_kernel hk hKp_mem

end

end CompactGroupCNN.Compact
