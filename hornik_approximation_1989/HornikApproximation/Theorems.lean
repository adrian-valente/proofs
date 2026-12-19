module

public import HornikApproximation.Basic
public import HornikApproximation.Squashing
public import HornikApproximation.StoneWeierstrass
public import HornikApproximation.Metrics
public import HornikApproximation.Approximation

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

/-! ## Theorem 2.3 -/

/-- **Theorem 2.3** (Hornik, Stinchcombe & White 1989).
Let `Ψ` be any squashing function. Then for every `r` and every probability
measure `μ` on `(ℝ^r, B^r)`, `ΣΠ'(Ψ)` is uniformly dense on compacta in `C'`
and `ρ_μ`-dense in `M'`.

**Proof sketch:**
1. By Lemma A.2 (documented in `Approximation.lean`), any continuous squashing
   function `F` can be uniformly approximated on `ℝ` by `Σ'(Ψ)` networks.
2. Lift this to `ΣΠ'(Ψ)` on `ℝ^r`: since `Σ'(Ψ) ⊆ ΣΠ'(Ψ)` (by
   `sigmaClass_subset_sigmaPiClass`), the approximation carries over.
3. Apply Theorem 2.2 with `G = F` (a continuous squashing function, which is
   continuous and nonconstant) to get that `ΣΠ'(F)` is uniformly dense on
   compacta in `C'`.
4. Since `ΣΠ'(F)` can be approximated by `ΣΠ'(Ψ)` (via Lemma A.2 lifted),
   `ΣΠ'(Ψ)` is also uniformly dense on compacta in `C'`.
5. The `ρ_μ`-density in `M'` follows as in Theorem 2.2.

**Status:** The uniform density part relies on Lemma A.2, which is documented
but not fully formalized in `Approximation.lean`. We state the theorem and
provide the proof for the `ρ_μ`-density part, which follows from the uniform
density part exactly as in Theorem 2.2. The uniform density part is left as
a `sorry` pending the completion of Lemma A.2. -/
theorem theorem_2_3 {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
    (Ψ : ℝ → ℝ) (hΨ : IsSquashing Ψ) :
    UniformDenseOnCompacta (sigmaPiClass Ψ r) (continuousClass r) ∧
    RhoMuDense (μ := μ) (sigmaPiClass Ψ r) (measurableClass r) := by
  -- The ρ_μ-density part follows from the uniform density part exactly as in Theorem 2.2.
  -- We first prove the uniform density part (which requires Lemma A.2).
  have h_unif : UniformDenseOnCompacta (sigmaPiClass Ψ r) (continuousClass r) := by
    -- This requires Lemma A.2: any continuous squashing function F can be
    -- uniformly approximated by Σ'(Ψ), and hence ΣΠ'(F) ⊆ closure(ΣΠ'(Ψ)).
    -- Since Theorem 2.1 gives density of ΣΠ'(F) for continuous nonconstant F,
    -- and a continuous squashing function exists (e.g., the logistic function),
    -- we would get the result.
    --
    -- The complete formalization of Lemma A.2 is future work (see Approximation.lean).
    sorry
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
1. By Lemma A.5 (documented in `Approximation.lean`), `Σ'(Ψ)` is uniformly
   dense on compacta in `C'`. This uses the cosine product identity
   (`cos_mul_cos`) to rewrite products as sums, reducing ΣΠ networks to Σ networks.
2. The `ρ_μ`-density in `M'` then follows as in Theorem 2.2.

**Status:** The uniform density part relies on Lemma A.5, which depends on
Lemmas A.2–A.4 and is documented but not fully formalized. We state the
theorem and provide the proof for the `ρ_μ`-density part conditional on the
uniform density part. -/
theorem theorem_2_4 {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
    (Ψ : ℝ → ℝ) (hΨ : IsSquashing Ψ) :
    UniformDenseOnCompacta (sigmaClass Ψ r) (continuousClass r) ∧
    RhoMuDense (μ := μ) (sigmaClass Ψ r) (measurableClass r) := by
  have h_unif : UniformDenseOnCompacta (sigmaClass Ψ r) (continuousClass r) := by
    -- This requires Lemma A.5 (see Approximation.lean for the proof sketch).
    -- Lemma A.5 itself depends on Lemmas A.2–A.4.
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
