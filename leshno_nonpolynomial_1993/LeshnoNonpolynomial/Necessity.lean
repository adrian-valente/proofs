module

public import LeshnoNonpolynomial.Basic

/-!
# Step 1: polynomial activations are not universal approximators

This file formalizes Step 1 of the proof of Theorem 1 of

* M. Leshno, V. Ya. Lin, A. Pinkus, and S. Schocken,
  *Multilayer Feedforward Networks With a Nonpolynomial Activation Function
  Can Approximate Any Function*, Neural Networks 6 (1993), 861–867.

**Step 1** states: if `σ` is a polynomial of degree `k`, then `Σ_n(σ)` is not
dense in `C(ℝ^n)`, because every function in `Σ_n(σ)` is then a polynomial of
degree at most `k`, and polynomials of bounded degree cannot approximate
`x ↦ x^(k+1)` uniformly on `[0,1]`.

The formal proof of the univariate core (`exists_eps_not_approx_poly`) uses the
argument that the polynomial functions of degree `≤ k` form a
*finite-dimensional* (hence closed) subspace of `C([0,1])`: if `x^(k+1)` were
uniformly approximable by them, it would lie in this closed subspace, forcing
a polynomial identity `q = X^(k+1)` on the infinite set `[0,1]`, contradicting
the degree bound.  The multivariate statement (`step1_not_dense`) restricts
every network function to a line `t ↦ t·e_i`, on which it becomes a univariate
polynomial of degree `≤ k`, and applies the core.
-/

@[expose] public section

namespace LeshnoNonpolynomial

open Set Polynomial
open scoped Topology

/-! ## Polynomial functions of bounded degree on `[0,1]` -/

/-- The monomial `x ↦ x^j` as a continuous map on the unit interval `[(0:ℝ), 1]`. -/
def monomialCFun (j : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x => x.1 ^ j, by fun_prop⟩

/-- The linear map sending a coefficient vector `c : Fin (k+1) → ℝ` to the
polynomial function `∑ j, c j * x^j` on the unit interval. -/
def polyCoeffMap (k : ℕ) : (Fin (k + 1) → ℝ) →ₗ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun c := ∑ j : Fin (k + 1), c j • monomialCFun (j : ℕ)
  map_add' c d := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [smul_smul]

/-- Evaluation of `polyCoeffMap` at a point of the unit interval. -/
theorem polyCoeffMap_apply (k : ℕ) (c : Fin (k + 1) → ℝ) (x : Set.Icc (0 : ℝ) 1) :
    (polyCoeffMap k c) x = ∑ j : Fin (k + 1), c j * x.1 ^ (j : ℕ) := by
  simp [polyCoeffMap, monomialCFun]

/-- The submodule of polynomial functions of degree `≤ k` on `[0,1]`, realized
as the range of `polyCoeffMap k`. -/
def polySubmodule (k : ℕ) : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
  LinearMap.range (polyCoeffMap k)

instance (k : ℕ) : FiniteDimensional ℝ (polySubmodule k) := by
  unfold polySubmodule
  infer_instance

/-- `polySubmodule k` is closed: finite-dimensional subspaces of a normed space
are closed. -/
theorem polySubmodule_isClosed (k : ℕ) :
    IsClosed (polySubmodule k : Set C(Set.Icc (0 : ℝ) 1, ℝ)) :=
  Submodule.isClosed_of_finiteDimensional _

/-- The continuous map `x ↦ q.eval x` on `[0,1]` lies in `polySubmodule k`
whenever `q` has degree `≤ k`. -/
theorem eval_mem_polySubmodule {k : ℕ} (q : Polynomial ℝ) (hq : q.natDegree ≤ k) :
    (⟨fun x : Set.Icc (0 : ℝ) 1 => q.eval x.1, by fun_prop⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)) ∈
      polySubmodule k := by
  let c' : ℕ → ℝ := fun i => if i < q.natDegree + 1 then q.coeff i else 0
  let c : Fin (k + 1) → ℝ := fun j => c' (j : ℕ)
  refine ⟨c, ?_⟩
  ext x
  simp only [ContinuousMap.coe_mk]
  rw [polyCoeffMap_apply]
  rw [Polynomial.eval_eq_sum_range]
  rw [Fin.sum_univ_eq_sum_range (fun i => c' i * x.1 ^ i) (k + 1)]
  have hsub : Finset.range (q.natDegree + 1) ⊆ Finset.range (k + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  calc
    (∑ i ∈ Finset.range (k + 1), c' i * x.1 ^ i)
        = ∑ i ∈ Finset.range (q.natDegree + 1), c' i * x.1 ^ i :=
      (Finset.sum_subset hsub (by
        intro i hi hmem
        rw [Finset.mem_range] at hi hmem
        have hnot : ¬i < q.natDegree + 1 := by omega
        simp only [c', ite_eq_right hnot, zero_mul])).symm
    _ = ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * x.1 ^ i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [c', ite_eq_left hi]

/-! ## Step 1: univariate core -/

/-- **Step 1 (univariate core).** Polynomials of degree `≤ k` cannot uniformly
approximate `x ↦ x^(k+1)` on `[0,1]`: there is a fixed `ε > 0` such that no
polynomial of degree `≤ k` comes within `ε` of `x^(k+1)` at every point of
`[0,1]`. -/
theorem exists_eps_not_approx_poly (k : ℕ) :
    ∃ ε > 0, ∀ q : Polynomial ℝ, q.natDegree ≤ k →
      ∃ x ∈ Set.Icc (0 : ℝ) 1, ε ≤ |q.eval x - x ^ (k + 1)| := by
  by_contra! h
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun x => x.1 ^ (k + 1), by fun_prop⟩
  have hg_closure : g ∈ closure (polySubmodule k : Set C(Set.Icc (0 : ℝ) 1, ℝ)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases h ε hε with ⟨q, hq, hq_approx⟩
    refine ⟨⟨fun x : Set.Icc (0 : ℝ) 1 => q.eval x.1, by fun_prop⟩,
      eval_mem_polySubmodule q hq, ?_⟩
    rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro x
    simp only [sub_apply, ContinuousMap.coe_mk, Real.norm_eq_abs, g]
    rw [abs_sub_comm]
    exact hq_approx x.1 x.2
  rw [(polySubmodule_isClosed k).closure_eq] at hg_closure
  change g ∈ LinearMap.range (polyCoeffMap k) at hg_closure
  rcases LinearMap.mem_range.mp hg_closure with ⟨c, hc⟩
  let q : Polynomial ℝ := ∑ j : Fin (k + 1), Polynomial.monomial (j : ℕ) (c j)
  have hq_eval (x : ℝ) : q.eval x = ∑ j : Fin (k + 1), c j * x ^ (j : ℕ) := by
    dsimp [q]
    have h (s : Finset (Fin (k + 1))) :
        (∑ j ∈ s, Polynomial.monomial (j : ℕ) (c j)).eval x = ∑ j ∈ s, c j * x ^ (j : ℕ) := by
      induction s using Finset.induction with
      | empty => simp
      | @insert j s hj ih => simp [hj, ih, Polynomial.eval_add, Polynomial.eval_monomial]
    simpa using h Finset.univ
  have heval : ∀ x ∈ Set.Icc (0 : ℝ) 1, q.eval x = x ^ (k + 1) := by
    intro x hx
    rw [hq_eval x]
    have hcx := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) => f ⟨x, hx⟩) hc
    rw [polyCoeffMap_apply] at hcx
    simp only [g, ContinuousMap.coe_mk] at hcx
    simpa using hcx
  have h_infinite : {x : ℝ | q.eval x = (Polynomial.X ^ (k + 1) : Polynomial ℝ).eval x}.Infinite := by
    apply Set.Infinite.mono ?_
      ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).mono Set.Ioo_subset_Icc_self)
    intro x hx
    simp only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_X]
    exact heval x hx
  have hq_eq : q = Polynomial.X ^ (k + 1) :=
    Polynomial.eq_of_infinite_eval_eq q (Polynomial.X ^ (k + 1)) h_infinite
  have h_deg_q : q.natDegree ≤ k := by
    dsimp [q]
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ ?_
    intro j _
    refine le_trans (Polynomial.natDegree_monomial_le (c j)) ?_
    omega
  rw [hq_eq, Polynomial.natDegree_X_pow] at h_deg_q
  omega

/-! ## Step 1: multivariate statement -/

/-- **Step 1 of the proof of Theorem 1.** If `σ` is (the evaluation of) a
polynomial `p`, then `Σ_n(σ)` is not uniformly dense on compacta in `C(ℝ^n)`.

The proof restricts to the line `t ↦ t·e_i` along any coordinate `i`: every
generator `σ(w·x + θ)` restricts to the univariate polynomial
`t ↦ p(w_i·t + θ)` of degree `≤ deg p`, so every function in `Σ_n(σ)` restricts
to a polynomial of degree `≤ deg p`, which by `exists_eps_not_approx_poly`
cannot approximate `t ↦ t^(deg p + 1)` on `[0,1]`. -/
theorem step1_not_dense (i : Fin n) {σ : ℝ → ℝ} (p : Polynomial ℝ) (hσ : ∀ x, σ x = p.eval x) :
    ¬ UniformDenseOnCompacta (networkSpan (n := n) σ : Set ((Fin n → ℝ) → ℝ)) continuousClass := by
  intro hdense
  rcases exists_eps_not_approx_poly p.natDegree with ⟨ε, hε, hbound⟩
  let lineEmb : ℝ → (Fin n → ℝ) := fun t j => if j = i then t else 0
  have hline_cont : Continuous lineEmb := by
    unfold lineEmb
    refine continuous_pi fun j => ?_
    by_cases h : j = i
    · simp only [ite_eq_left h]
      fun_prop
    · simp only [ite_eq_right h]
      fun_prop
  let K : Set (Fin n → ℝ) := lineEmb '' Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image hline_cont
  let g : (Fin n → ℝ) → ℝ := fun x => (x i) ^ (p.natDegree + 1)
  have hg_cont : Continuous g := by
    unfold g
    fun_prop
  rcases hdense K hK g hg_cont ε hε with ⟨f, hf_mem, hf_approx⟩
  have h_restrict : ∃ q : Polynomial ℝ, q.natDegree ≤ p.natDegree ∧
      ∀ t, f (lineEmb t) = q.eval t := by
    refine Submodule.span_induction
      (p := fun f _ => ∃ q : Polynomial ℝ, q.natDegree ≤ p.natDegree ∧
        ∀ t, f (lineEmb t) = q.eval t) ?_ ?_ ?_ ?_ hf_mem
    · intro f' hf'
      rcases hf' with ⟨w, θ, rfl⟩
      refine ⟨p.comp (Polynomial.C (w i) * Polynomial.X + Polynomial.C θ), ?_, ?_⟩
      · refine le_trans Polynomial.natDegree_comp_le ?_
        have h_aff : (Polynomial.C (w i) * Polynomial.X + Polynomial.C θ).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · refine le_trans Polynomial.natDegree_mul_le ?_
            simp
          · simp
        simpa using Nat.mul_le_mul_left p.natDegree h_aff
      · intro t
        rw [show networkFun σ w θ (lineEmb t) = p.eval (w i * t + θ) by
          simp [networkFun, affineMap, hσ, lineEmb, mul_ite, Finset.sum_ite_eq']]
        simp [Polynomial.eval_comp]
    · refine ⟨0, by simp, fun t => by simp⟩
    · intro f₁ f₂ _ _ ⟨q₁, hq₁, hq₁eq⟩ ⟨q₂, hq₂, hq₂eq⟩
      refine ⟨q₁ + q₂, le_trans (Polynomial.natDegree_add_le _ _) (max_le hq₁ hq₂), ?_⟩
      intro t
      simp [hq₁eq t, hq₂eq t, Polynomial.eval_add]
    · intro a f' _ ⟨q', hq', hq'eq⟩
      refine ⟨Polynomial.C a * q', ?_, ?_⟩
      · refine le_trans Polynomial.natDegree_mul_le ?_
        simpa using hq'
      · intro t
        simp [hq'eq t]
  rcases h_restrict with ⟨q, hq_deg, hq_eq⟩
  rcases hbound q hq_deg with ⟨t, ht, ht_bound⟩
  have hft := hf_approx (lineEmb t) ⟨t, ht, rfl⟩
  have hgt : g (lineEmb t) = t ^ (p.natDegree + 1) := by
    simp [g, lineEmb]
  rw [hq_eq t, hgt] at hft
  linarith

end LeshnoNonpolynomial
