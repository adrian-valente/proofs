module

public import HornikApproximation.Basic
public import HornikApproximation.Squashing
public import HornikApproximation.StoneWeierstrass
public import HornikApproximation.Metrics
public import HornikApproximation.Approximation
public import HornikApproximation.CosineSquasher

/-!
# Hornik (1989): main theorems (2.2, 2.3, 2.4)

This file states and proves the main universal approximation theorems from

* Kurt Hornik, Maxwell Stinchcombe, and Halbert White,
  *Multilayer Feedforward Networks are Universal Approximators*,
  Neural Networks 2 (1989), 359–366.

## Contents

* `RhoMuDense` — the predicate "`S` is `ρ_μ`-dense in `T`"
* `uniformDenseOnCompacta_imp_rhoMuDense` — uniform density on compacta
  implies `ρ_μ`-density for continuous target functions
* **Theorem 2.2** — for continuous nonconstant `G`, `ΣΠ'(G)` is `ρ_μ`-dense in `M'`
* **Theorem 2.3** — for any squashing `Ψ`, `ΣΠ'(Ψ)` is uniformly dense on compacta
  in `C'` and `ρ_μ`-dense in `M'` (requires Lemma A.2, partially documented)
* **Theorem 2.4** — for any squashing `Ψ`, `Σ'(Ψ)` is uniformly dense on compacta
  in `C'` and `ρ_μ`-dense in `M'` (requires Lemma A.5, partially documented)
-/

@[expose] public section

namespace HornikApproximation

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal NNReal

/-! ## `ρ_μ`-density predicate -/

/-- A set `S` of functions is **`ρ_μ`-dense** in a set `T` if for every `f ∈ T`
and every `ε > 0`, there exists `g ∈ S` with `ρ_μ(f, g) < ε`.

This formalizes the notion of density with respect to the `ρ_μ` metric
(Definition 2.9 of the paper). -/
def RhoMuDense {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
    (S T : Set ((Fin r → ℝ) → ℝ)) : Prop :=
  ∀ f ∈ T, ∀ ε > 0, ∃ g ∈ S, rhoMu μ f g < ε

/-- If `S` is `ρ_μ`-dense in `T'` and `T ⊆ T'`, then `S` is `ρ_μ`-dense in `T`. -/
theorem RhoMuDense.mono_right {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
    {S T T' : Set ((Fin r → ℝ) → ℝ)}
    (h : RhoMuDense (μ := μ) S T') (hst : T ⊆ T') : RhoMuDense (μ := μ) S T := by
  intro f hf ε hε
  exact h f (hst hf) ε hε

/-! ## Uniform density on compacta implies `ρ_μ`-density -/

/-- If `S` is uniformly dense on compacta in the continuous functions, then `S`
is `ρ_μ`-dense in the continuous functions.

**Proof:** Given continuous `f` and `ε > 0`:
1. By inner regularity of `μ`, pick a compact `K` with `μ(K^c) < ε/2`.
2. By uniform density, pick `g ∈ S` with `sup_{x∈K} |g(x) - f(x)| < ε/2`.
3. Then `{x : |g(x) - f(x)| > ε/2} ⊆ K^c`, so
   `(μ {x | ε/2 < |g x - f x|}).toReal ≤ (μ (K^c)).toReal < ε/2`.
4. Hence `ρ_μ(f, g) ≤ ε/2 < ε`. -/
theorem uniformDenseOnCompacta_imp_rhoMuDense {r : ℕ} {μ : Measure (Fin r → ℝ)}
    [IsProbabilityMeasure μ] {S : Set ((Fin r → ℝ) → ℝ)}
    (h_unif : UniformDenseOnCompacta S (continuousClass r)) :
    RhoMuDense (μ := μ) S (continuousClass r) := by
  intro f hf ε hε
  have hf_cont : Continuous f := hf
  have hε2_pos : 0 < ε / 2 := by linarith
  -- Step 1: Find a compact K with small complement measure.
  have h_ennreal_pos : (ENNReal.ofReal (ε / 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hε2_pos).ne'
  rcases MeasurableSet.exists_isCompact_sdiff_lt (μ := μ) MeasurableSet.univ
    (by simp) h_ennreal_pos with ⟨K, _, hK_compact, hK_diff⟩
  -- hK_diff : μ (Set.univ \ K) < ENNReal.ofReal (ε / 2)
  have hK_diff_real : (μ (Set.univ \ K)).toReal < ε / 2 := by
    have h_ne_top : μ (Set.univ \ K) ≠ ∞ := measure_ne_top _ _
    have h_ofReal_ne_top : ENNReal.ofReal (ε / 2) ≠ ∞ := by simp
    have h_ofReal_toReal : (ENNReal.ofReal (ε / 2)).toReal = ε / 2 :=
      ENNReal.toReal_ofReal (by linarith)
    rw [← h_ofReal_toReal]
    rw [ENNReal.toReal_lt_toReal h_ne_top h_ofReal_ne_top]
    exact hK_diff
  -- Step 2: By uniform density, get g ∈ S close to f on K.
  rcases h_unif K hK_compact f hf (ε / 2) hε2_pos with ⟨g, hg_mem, hg_approx⟩
  -- hg_approx : ∀ x ∈ K, |g x - f x| < ε / 2
  refine ⟨g, hg_mem, ?_⟩
  -- Step 3: Show ρ_μ(f, g) < ε using δ = ε/2 as witness.
  -- Note: |g x - f x| = |f x - g x| by abs_sub_comm
  have h_sub : {x | ε / 2 < |f x - g x|} ⊆ Set.univ \ K := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    rw [Set.mem_sdiff]
    refine ⟨Set.mem_univ _, ?_⟩
    intro hxK
    have h_lt := hg_approx x hxK
    -- h_lt : |g x - f x| < ε/2, we need |f x - g x| < ε/2
    rw [abs_sub_comm] at h_lt
    linarith
  have h_measure_lt : (μ {x | ε / 2 < |f x - g x|}).toReal < ε / 2 := by
    have h_le : (μ {x | ε / 2 < |f x - g x|}).toReal ≤ (μ (Set.univ \ K)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h_sub)
    linarith
  -- Step 4: Conclude ρ_μ(f, g) ≤ ε/2 < ε.
  have h_rho_le : rhoMu μ f g ≤ ε / 2 :=
    rhoMu_le_of_measure_lt (μ := μ) hε2_pos h_measure_lt
  linarith

/-! ## Theorem 2.2 -/

/-- **Theorem 2.2** (Hornik, Stinchcombe & White 1989).
Let `G` be any continuous nonconstant function from `ℝ` to `ℝ`.
Then for every `r` and every probability measure `μ` on `(ℝ^r, B^r)`,
`ΣΠ'(G)` is `ρ_μ`-dense in `M'` (the class of measurable functions).

**Proof:** 
1. By Theorem 2.1, `ΣΠ'(G)` is uniformly dense on compacta in `C'`.
2. By `uniformDenseOnCompacta_imp_rhoMuDense`, `ΣΠ'(G)` is `ρ_μ`-dense in `C'`.
3. By Lemma A.1, `C'` is `ρ_μ`-dense in `M'`.
4. Given `f ∈ M'` and `ε > 0`: pick continuous `h` with `ρ_μ(f, h) < ε/2`
   (Lemma A.1), then pick `g ∈ ΣΠ'(G)` with `ρ_μ(h, g) < ε/2` (step 2).
   By the triangle inequality `rhoMu_lt_add`, `ρ_μ(f, g) < ε`. -/
theorem theorem_2_2 {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
    (G : ℝ → ℝ) (hG : Continuous G) (hGnonconst : ¬ ∀ a b, G a = G b) :
    RhoMuDense (μ := μ) (sigmaPiClass G r) (measurableClass r) := by
  -- Step 1: ΣΠ'(G) is uniformly dense on compacta in C' (Theorem 2.1)
  have h_unif : UniformDenseOnCompacta (sigmaPiClass G r) (continuousClass r) :=
    theorem_2_1 G hG hGnonconst r
  -- Step 2: Hence ΣΠ'(G) is ρ_μ-dense in C'
  have h_rhoDense_C : RhoMuDense (μ := μ) (sigmaPiClass G r) (continuousClass r) :=
    uniformDenseOnCompacta_imp_rhoMuDense (μ := μ) h_unif
  -- Step 3: Prove ρ_μ-density in M' using Lemma A.1 and triangle inequality
  intro f hf ε hε
  have hf_meas : Measurable f := hf
  have hε2_pos : 0 < ε / 2 := by linarith
  -- Get a continuous h close to f in ρ_μ (Lemma A.1)
  rcases lemma_A_1 (μ := μ) hf_meas (ε / 2) hε2_pos with ⟨h, hh_cont, hh_rho⟩
  -- hh_rho : rhoMu μ f h < ε / 2
  have hh_mem_C : h ∈ continuousClass r := hh_cont
  -- Get g ∈ ΣΠ'(G) close to h in ρ_μ
  rcases h_rhoDense_C h hh_mem_C (ε / 2) hε2_pos with ⟨g, hg_mem, hg_rho⟩
  -- hg_rho : rhoMu μ h g < ε / 2
  refine ⟨g, hg_mem, ?_⟩
  -- Combine using the specialized triangle inequality
  have h_total : rhoMu μ f g < ε / 2 + ε / 2 :=
    rhoMu_lt_add (μ := μ) hε2_pos hε2_pos hh_rho hg_rho
  linarith

/-! ## Lifting Lemma A.2 to ΣΠ networks -/

/-- A finite product of functions in `ΣΠ'(G)` is again in `ΣΠ'(G)`.
This follows from `sigmaPiClass_mul` by induction on the finite set. -/
lemma sigmaPiClass_finset_prod {G : ℝ → ℝ} {r : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → (Fin r → ℝ) → ℝ) (hf : ∀ i ∈ s, f i ∈ sigmaPiClass G r)
    (hGnonconst : ¬ ∀ a b, G a = G b) : (∏ i ∈ s, f i) ∈ sigmaPiClass G r := by
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    exact constant_mem_sigmaPiClass (r := r) hGnonconst (1 : ℝ)
  | insert i s his ih =>
    rw [Finset.prod_insert his]
    have hi : f i ∈ sigmaPiClass G r := hf i (Finset.mem_insert_self i s)
    have hs : (∏ j ∈ s, f j) ∈ sigmaPiClass G r :=
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact sigmaPiClass_mul hi hs

/-- A finite sum of functions in `ΣΠ'(G)` is again in `ΣΠ'(G)`.
This follows from `sigmaPiClass_add` by induction on the finite set. -/
lemma sigmaPiClass_finset_sum {G : ℝ → ℝ} {r : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → (Fin r → ℝ) → ℝ) (hf : ∀ i ∈ s, f i ∈ sigmaPiClass G r) :
    (∑ i ∈ s, f i) ∈ sigmaPiClass G r := by
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact zero_mem_sigmaPiClass G r
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    have hi : f i ∈ sigmaPiClass G r := hf i (Finset.mem_insert_self i s)
    have hs : (∑ j ∈ s, f j) ∈ sigmaPiClass G r :=
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact sigmaPiClass_add hi hs

/-- **Lifting lemma**: If `F` is a continuous squashing function and `Ψ` is any squashing
function, then any `h ∈ ΣΠ'(F)` can be uniformly approximated on compacta by `ΣΠ'(Ψ)`.

This is the key step to extend Theorem 2.1 from continuous activations to arbitrary
squashing functions (Theorem 2.3). It uses Lemma A.2 to approximate `F` by `Σ'(Ψ)`
uniformly on `ℝ`, then lifts this approximation to `ΣΠ` networks via the product
approximation bound (`prod_approx_bound`). -/
lemma sigmaPiClass_approx_of_lemma_A2 {F Ψ : ℝ → ℝ} (hF : IsSquashing F)
    (hFcont : Continuous F) (hΨ : IsSquashing Ψ) {r : ℕ}
    {h : (Fin r → ℝ) → ℝ} (hh : h ∈ sigmaPiClass F r)
    (K : Set (Fin r → ℝ)) (_hK : IsCompact K) {ε : ℝ} (hε : ε > 0) :
    ∃ g ∈ sigmaPiClass Ψ r, ∀ x ∈ K, |g x - h x| < ε := by
  rcases hh with ⟨N, β, l, w, b, h_eq⟩
  rw [h_eq]
  -- Goal: ∃ g ∈ sigmaPiClass Ψ r, ∀ x ∈ K, |g x - (sigmaPiNetworkAffine F β (fun j => Fin (l j)) w b) x| < ε
  -- Compute the total weight S = ∑_j |β_j| * l_j
  set S := ∑ j : Fin N, |β j| * (l j : ℝ) with hS_def
  have hS_nonneg : 0 ≤ S := by
    rw [hS_def]
    refine Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (by exact mod_cast Nat.zero_le (l j))
  -- Choose δ = ε / (S + 1) > 0
  set δ := ε / (S + 1) with hδ_def
  have hδ_pos : 0 < δ := by
    rw [hδ_def]
    refine div_pos hε (by linarith)
  -- By Lemma A.2, get H ∈ Σ'(Ψ) approximating F within δ globally, with 0 ≤ H ≤ 1
  rcases lemma_A_2 hF hFcont hΨ hδ_pos with ⟨H, hH_mem, ⟨hH_approx, hH_bounds⟩⟩
  have hH_abs_le_one : ∀ x, |H x| ≤ 1 := by
    intro x
    rcases hH_bounds x with ⟨hlo, hhi⟩
    rw [abs_le]
    constructor <;> linarith
  have hF_abs_le_one : ∀ x, |F x| ≤ 1 := hF.abs_le_one
  -- Ψ is nonconstant (since it's a squashing function)
  have hΨ_nonconst : ¬ ∀ a b, Ψ a = Ψ b := by
    rcases hΨ.exists_ne with ⟨a, b, hne⟩
    intro h; apply hne; exact h a b
  -- For each (j,k), H ∘ A_{jk} ∈ Σ'(Ψ) via sigmaClassℝ_comp_affine
  have hH_comp_mem : ∀ (j : Fin N) (k : Fin (l j)),
      (H ∘ affineMap (w j k) (b j k)) ∈ sigmaClass Ψ r := by
    intro j k
    exact sigmaClassℝ_comp_affine hH_mem (w j k) (b j k)
  -- Each H ∘ A_{jk} is also in ΣΠ'(Ψ)
  have hH_comp_mem_pi : ∀ (j : Fin N) (k : Fin (l j)),
      (H ∘ affineMap (w j k) (b j k)) ∈ sigmaPiClass Ψ r := by
    intro j k
    exact sigmaClass_subset_sigmaPiClass Ψ r (hH_comp_mem j k)
  -- For each j, the product Q_j = ∏_k (H ∘ A_{jk}) is in ΣΠ'(Ψ)
  have h_prod_mem : ∀ (j : Fin N),
      (∏ k : Fin (l j), (H ∘ affineMap (w j k) (b j k))) ∈ sigmaPiClass Ψ r := by
    intro j
    have h_mem : ∀ k ∈ (Finset.univ : Finset (Fin (l j))),
        (H ∘ affineMap (w j k) (b j k)) ∈ sigmaPiClass Ψ r := by
      intro k _; exact hH_comp_mem_pi j k
    have h_prod_finset := sigmaPiClass_finset_prod (Finset.univ : Finset (Fin (l j)))
      (fun k => H ∘ affineMap (w j k) (b j k)) h_mem hΨ_nonconst
    simpa using h_prod_finset
  -- Each term β_j • Q_j is in ΣΠ'(Ψ)
  have h_term_mem : ∀ (j : Fin N),
      (β j • (∏ k : Fin (l j), (H ∘ affineMap (w j k) (b j k)))) ∈ sigmaPiClass Ψ r := by
    intro j
    exact sigmaPiClass_smul (β j) (h_prod_mem j)
  -- The sum g = Σ_j β_j • Q_j is in ΣΠ'(Ψ)
  set g := ∑ j : Fin N, β j • (∏ k : Fin (l j), (H ∘ affineMap (w j k) (b j k))) with hg_def
  have hg_mem : g ∈ sigmaPiClass Ψ r := by
    rw [hg_def]
    -- Convert Fintype sum to Finset sum
    have h_sum_finset : (∑ j : Fin N, β j • (∏ k : Fin (l j), (H ∘ affineMap (w j k) (b j k)))) =
        ∑ j ∈ (Finset.univ : Finset (Fin N)), β j • (∏ k : Fin (l j), (H ∘ affineMap (w j k) (b j k))) := by
      simp
    rw [h_sum_finset]
    refine sigmaPiClass_finset_sum (Finset.univ : Finset (Fin N))
      (fun j => β j • (∏ k : Fin (l j), (H ∘ affineMap (w j k) (b j k)))) ?_
    intro j _
    exact h_term_mem j
  refine ⟨g, hg_mem, ?_⟩
  intro x hx
  -- Now bound |g x - h x|
  -- h x = ∑ j, β j * ∏ k, F (A_{jk} x)
  -- g x = ∑ j, β j * ∏ k, H (A_{jk} x)
  have hhx : (sigmaPiNetworkAffine F β (fun j => Fin (l j)) w b) x =
      ∑ j : Fin N, β j * (∏ k : Fin (l j), F (affineMap (w j k) (b j k) x)) := by
    simp [sigmaPiNetworkAffine, sigmaPiNetwork]
  have hgx : g x = ∑ j : Fin N, β j * (∏ k : Fin (l j), H (affineMap (w j k) (b j k) x)) := by
    rw [hg_def]
    simp [smul_eq_mul]
  rw [hhx, hgx]
  -- Goal: |∑ j, β j * ∏ k, H(A_{jk} x) - ∑ j, β j * ∏ k, F(A_{jk} x)| < ε
  -- Rewrite as |∑ j, β j * (∏ k, H(A_{jk} x) - ∏ k, F(A_{jk} x))|
  have h_diff : (∑ j : Fin N, β j * (∏ k : Fin (l j), H (affineMap (w j k) (b j k) x))) -
      (∑ j : Fin N, β j * (∏ k : Fin (l j), F (affineMap (w j k) (b j k) x))) =
      ∑ j : Fin N, β j * ((∏ k : Fin (l j), H (affineMap (w j k) (b j k) x)) -
        (∏ k : Fin (l j), F (affineMap (w j k) (b j k) x))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h_diff]
  -- Now bound |∑ j, β j * (P_j - Q_j)| ≤ ∑ j, |β j| * |P_j - Q_j|
  have h_triangle : |∑ j : Fin N, β j * ((∏ k : Fin (l j), H (affineMap (w j k) (b j k) x)) -
      (∏ k : Fin (l j), F (affineMap (w j k) (b j k) x)))| ≤
      ∑ j : Fin N, |β j| * |(∏ k : Fin (l j), H (affineMap (w j k) (b j k) x)) -
        (∏ k : Fin (l j), F (affineMap (w j k) (b j k) x))| := by
    calc
      |∑ j : Fin N, β j * ((∏ k : Fin (l j), H (affineMap (w j k) (b j k) x)) -
        (∏ k : Fin (l j), F (affineMap (w j k) (b j k) x)))|
          ≤ ∑ j : Fin N, |β j * ((∏ k : Fin (l j), H (affineMap (w j k) (b j k) x)) -
            (∏ k : Fin (l j), F (affineMap (w j k) (b j k) x)))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin N, |β j| * |(∏ k : Fin (l j), H (affineMap (w j k) (b j k) x)) -
            (∏ k : Fin (l j), F (affineMap (w j k) (b j k) x))| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul]
  refine lt_of_le_of_lt h_triangle ?_
  -- Now bound each term using prod_approx_bound
  have h_each_bound : ∀ j : Fin N,
      |(∏ k : Fin (l j), H (affineMap (w j k) (b j k) x)) -
      (∏ k : Fin (l j), F (affineMap (w j k) (b j k) x))| ≤ (l j : ℝ) * δ := by
    intro j
    -- Convert Fin product to Finset product over univ
    have h_prod_eq_H : (∏ k : Fin (l j), H (affineMap (w j k) (b j k) x)) =
        ∏ k ∈ (Finset.univ : Finset (Fin (l j))), H (affineMap (w j k) (b j k) x) := by simp
    have h_prod_eq_F : (∏ k : Fin (l j), F (affineMap (w j k) (b j k) x)) =
        ∏ k ∈ (Finset.univ : Finset (Fin (l j))), F (affineMap (w j k) (b j k) x) := by simp
    rw [h_prod_eq_H, h_prod_eq_F]
    -- Apply prod_approx_bound
    have h_bound_H : ∀ k ∈ (Finset.univ : Finset (Fin (l j))),
        |H (affineMap (w j k) (b j k) x)| ≤ 1 := by
      intro k _; exact hH_abs_le_one _
    have h_bound_F : ∀ k ∈ (Finset.univ : Finset (Fin (l j))),
        |F (affineMap (w j k) (b j k) x)| ≤ 1 := by
      intro k _; exact hF_abs_le_one _
    have h_approx_FH : ∀ k ∈ (Finset.univ : Finset (Fin (l j))),
        |F (affineMap (w j k) (b j k) x) - H (affineMap (w j k) (b j k) x)| < δ := by
      intro k _; exact hH_approx _
    have h_card : ((Finset.univ : Finset (Fin (l j))).card : ℝ) = (l j : ℝ) := by simp
    have h_bound := prod_approx_bound (Finset.univ : Finset (Fin (l j)))
      (fun k => F (affineMap (w j k) (b j k) x))
      (fun k => H (affineMap (w j k) (b j k) x))
      h_bound_F h_bound_H h_approx_FH
    -- h_bound : |∏ F - ∏ H| ≤ card * δ
    -- We need |∏ H - ∏ F| ≤ (l j) * δ
    rw [abs_sub_comm] at h_bound
    rw [h_card] at h_bound
    exact h_bound
  -- Now combine: ∑ j, |β j| * |P_j - Q_j| ≤ ∑ j, |β j| * ((l j) * δ) = δ * S
  have h_sum_bound : (∑ j : Fin N, |β j| * |(∏ k : Fin (l j), H (affineMap (w j k) (b j k) x)) -
      (∏ k : Fin (l j), F (affineMap (w j k) (b j k) x))|) ≤
      ∑ j : Fin N, |β j| * ((l j : ℝ) * δ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_left (h_each_bound j) (abs_nonneg _)
  have h_sum_eq : (∑ j : Fin N, |β j| * ((l j : ℝ) * δ)) = δ * S := by
    rw [hS_def]
    calc
      (∑ j : Fin N, |β j| * ((l j : ℝ) * δ)) = (∑ j : Fin N, (|β j| * (l j : ℝ)) * δ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      _ = (∑ j : Fin N, |β j| * (l j : ℝ)) * δ := by rw [Finset.sum_mul]
      _ = S * δ := by rw [hS_def]
      _ = δ * S := mul_comm _ _
  rw [h_sum_eq] at h_sum_bound
  -- Now: δ * S < ε because δ = ε / (S + 1) and S ≥ 0
  have h_final : δ * S < ε := by
    rw [hδ_def]
    have hS_plus_one_pos : 0 < S + 1 := by linarith
    have h_ratio_lt_one : S / (S + 1) < 1 := by
      refine (div_lt_one ?_).mpr (by linarith)
      exact hS_plus_one_pos
    calc
      (ε / (S + 1)) * S = ε * (S / (S + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left h_ratio_lt_one hε
      _ = ε := by ring
  -- Combine all bounds
  linarith

/-! ## Theorem 2.3 -/

/-- **Theorem 2.3** (Hornik, Stinchcombe & White 1989).
Let `Ψ` be any squashing function. Then for every `r` and every probability
measure `μ` on `(ℝ^r, B^r)`, `ΣΠ'(Ψ)` is uniformly dense on compacta in `C'`
and `ρ_μ`-dense in `M'`.

**Proof:**
1. Let `F = cosineSquasher`, a continuous squashing function (from `CosineSquasher.lean`).
2. By Theorem 2.1, `ΣΠ'(F)` is uniformly dense on compacta in `C'`
   (since `F` is continuous and nonconstant).
3. By Lemma A.2 (`lemma_A_2` in `Approximation.lean`), `F` can be uniformly
   approximated on `ℝ` by `Σ'(Ψ)` networks.
4. By the lifting lemma (`sigmaPiClass_approx_of_lemma_A2`), any function in
   `ΣΠ'(F)` can be uniformly approximated on compacta by `ΣΠ'(Ψ)`.
5. Combining steps 2 and 4: given any continuous `f`, compact `K`, and `ε > 0`,
   first approximate `f` by `h ∈ ΣΠ'(F)` within `ε/2` on `K` (Theorem 2.1),
   then approximate `h` by `g ∈ ΣΠ'(Ψ)` within `ε/2` on `K` (lifting lemma).
   By the triangle inequality, `|g(x) - f(x)| < ε` on `K`.
6. The `ρ_μ`-density in `M'` follows from uniform density as in Theorem 2.2. -/
theorem theorem_2_3 {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
    (Ψ : ℝ → ℝ) (hΨ : IsSquashing Ψ) :
    UniformDenseOnCompacta (sigmaPiClass Ψ r) (continuousClass r) ∧
    RhoMuDense (μ := μ) (sigmaPiClass Ψ r) (measurableClass r) := by
  -- The uniform density part uses the cosine squasher as the continuous activation
  have h_unif : UniformDenseOnCompacta (sigmaPiClass Ψ r) (continuousClass r) := by
    intro K hK f hf ε hε
    have hf_cont : Continuous f := hf
    have hε2_pos : 0 < ε / 2 := by linarith
    -- Step 1: Use F = cosineSquasher (continuous, nonconstant squashing function)
    set F := cosineSquasher with hF_def
    have hF_squashing : IsSquashing F := cosineSquasher_isSquashing
    have hF_cont : Continuous F := continuous_cosineSquasher
    have hF_nonconst : ¬ ∀ a b, F a = F b := by
      rcases hF_squashing.exists_ne with ⟨a, b, hne⟩
      intro h; apply hne; exact h a b
    -- Step 2: By Theorem 2.1, approximate f by h ∈ ΣΠ'(F) within ε/2 on K
    have h_unif_F : UniformDenseOnCompacta (sigmaPiClass F r) (continuousClass r) :=
      theorem_2_1 F hF_cont hF_nonconst r
    rcases h_unif_F K hK f hf (ε / 2) hε2_pos with ⟨h, hh_mem, hh_approx⟩
    -- hh_approx : ∀ x ∈ K, |h x - f x| < ε / 2
    -- Step 3: By the lifting lemma, approximate h by g ∈ ΣΠ'(Ψ) within ε/2 on K
    rcases sigmaPiClass_approx_of_lemma_A2 hF_squashing hF_cont hΨ hh_mem K hK (ε := ε / 2) hε2_pos with
      ⟨g, hg_mem, hg_approx⟩
    -- hg_approx : ∀ x ∈ K, |g x - h x| < ε / 2
    -- Step 4: Combine using triangle inequality
    refine ⟨g, hg_mem, ?_⟩
    intro x hx
    have h1 : |g x - h x| < ε / 2 := hg_approx x hx
    have h2 : |h x - f x| < ε / 2 := hh_approx x hx
    have h_triangle : |g x - f x| ≤ |g x - h x| + |h x - f x| := by
      have h_eq : g x - f x = (g x - h x) + (h x - f x) := by ring
      rw [h_eq]
      exact abs_add_le _ _
    linarith
  have h_rhoDense : RhoMuDense (μ := μ) (sigmaPiClass Ψ r) (measurableClass r) := by
    -- This follows from h_unif exactly as in Theorem 2.2
    have h_rhoDense_C : RhoMuDense (μ := μ) (sigmaPiClass Ψ r) (continuousClass r) :=
      uniformDenseOnCompacta_imp_rhoMuDense (μ := μ) h_unif
    intro f hf ε hε
    have hf_meas : Measurable f := hf
    have hε2_pos : 0 < ε / 2 := by linarith
    rcases lemma_A_1 (μ := μ) hf_meas (ε / 2) hε2_pos with ⟨h, hh_cont, hh_rho⟩
    have hh_mem_C : h ∈ continuousClass r := hh_cont
    rcases h_rhoDense_C h hh_mem_C (ε / 2) hε2_pos with ⟨g, hg_mem, hg_rho⟩
    refine ⟨g, hg_mem, ?_⟩
    have h_total : rhoMu μ f g < ε / 2 + ε / 2 :=
      rhoMu_lt_add (μ := μ) hε2_pos hε2_pos hh_rho hg_rho
    linarith
  exact ⟨h_unif, h_rhoDense⟩

/-! ## Theorem 2.4 -/

/-- **Theorem 2.4** (Hornik, Stinchcombe & White 1989).
Let `Ψ` be any squashing function. Then for every `r` and every probability
measure `μ` on `(ℝ^r, B^r)`, `Σ'(Ψ)` is uniformly dense on compacta in `C'`
and `ρ_μ`-dense in `M'`.

**Proof sketch:**
1. By Lemma A.5, `Σ'(Ψ)` is uniformly dense on compacta in `C'`. This uses the
   cosine product identity (`cos_mul_cos`) to rewrite products as sums, reducing
   ΣΠ networks to Σ networks. Lemma A.5 depends on Lemmas A.2–A.4:
   - Lemma A.2 (proved): continuous squashing functions can be approximated by `Σ'(Ψ)`
   - Lemma A.3 (in progress): `cos` can be approximated by `Σ'(Ψ)` on compact intervals
   - Lemma A.4 (in progress): trigonometric polynomials can be approximated by `Σ'(Ψ)`
   - Lemma A.5 (in progress): `Σ'(Ψ)` is uniformly dense on compacta in `C'`
2. The `ρ_μ`-density in `M'` then follows from uniform density as in Theorem 2.2
   (already proved below, conditional on the uniform density part).

**Status:** The uniform density part relies on Lemma A.5, which is being proved
by another agent (depends on Lemmas A.3 and A.4). The `ρ_μ`-density part is
fully proved below, conditional on the uniform density part. -/
theorem theorem_2_4 {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
    (Ψ : ℝ → ℝ) (hΨ : IsSquashing Ψ) :
    UniformDenseOnCompacta (sigmaClass Ψ r) (continuousClass r) ∧
    RhoMuDense (μ := μ) (sigmaClass Ψ r) (measurableClass r) := by
  have h_unif : UniformDenseOnCompacta (sigmaClass Ψ r) (continuousClass r) := by
    -- TODO: This requires Lemma A.5 (being proved by another agent).
    -- Lemma A.5 depends on Lemmas A.3 and A.4 (also in progress).
    -- Once Lemma A.5 is available, this sorry can be replaced with:
    --   exact lemma_A_5 Ψ hΨ r
    sorry
  have h_rhoDense : RhoMuDense (μ := μ) (sigmaClass Ψ r) (measurableClass r) := by
    have h_rhoDense_C : RhoMuDense (μ := μ) (sigmaClass Ψ r) (continuousClass r) :=
      uniformDenseOnCompacta_imp_rhoMuDense (μ := μ) h_unif
    intro f hf ε hε
    have hf_meas : Measurable f := hf
    have hε2_pos : 0 < ε / 2 := by linarith
    rcases lemma_A_1 (μ := μ) hf_meas (ε / 2) hε2_pos with ⟨h, hh_cont, hh_rho⟩
    have hh_mem_C : h ∈ continuousClass r := hh_cont
    rcases h_rhoDense_C h hh_mem_C (ε / 2) hε2_pos with ⟨g, hg_mem, hg_rho⟩
    refine ⟨g, hg_mem, ?_⟩
    have h_total : rhoMu μ f g < ε / 2 + ε / 2 :=
      rhoMu_lt_add (μ := μ) hε2_pos hε2_pos hh_rho hg_rho
    linarith
  exact ⟨h_unif, h_rhoDense⟩

end HornikApproximation
