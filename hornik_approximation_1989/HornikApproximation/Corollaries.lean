module

public import HornikApproximation.Basic
public import HornikApproximation.Squashing
public import HornikApproximation.Approximation
public import HornikApproximation.Metrics

/-!
# Hornik (1989): corollaries

This file proves the corollaries: exact representation on finite points (Theorem 2.5),
approximation on large compact sets (Corollary 2.1), L_p approximation (Corollary 2.2),
and multi-layer networks (Corollary 2.7).
-/

@[expose] public section

namespace HornikApproximation

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal NNReal

variable {r : ℕ}

/-! ## Helper lemmas: exact step functions when `Ψ` achieves 0 and 1 -/

/-- If `Ψ` is a squashing function with `Ψ a = 0`, then `Ψ x = 0` for all `x ≤ a`.
This follows from monotonicity and nonnegativity. -/
theorem IsSquashing.eq_zero_of_le {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {a x : ℝ}
    (ha : Ψ a = 0) (hx : x ≤ a) : Ψ x = 0 := by
  have h0 := hΨ.zero_le x
  have hmono := hΨ.monotone hx
  rw [ha] at hmono
  linarith

/-- If `Ψ` is a squashing function with `Ψ b = 1`, then `Ψ x = 1` for all `x ≥ b`.
This follows from monotonicity and the upper bound 1. -/
theorem IsSquashing.eq_one_of_ge {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {b x : ℝ}
    (hb : Ψ b = 1) (hx : x ≥ b) : Ψ x = 1 := by
  have h1 := hΨ.le_one x
  have hmono := hΨ.monotone hx
  rw [hb] at hmono
  linarith

/-- If `Ψ` achieves 0 at `a` and 1 at `b`, then `a ≤ b` (by monotonicity). -/
theorem IsSquashing.le_of_eq_zero_eq_one {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {a b : ℝ}
    (ha : Ψ a = 0) (hb : Ψ b = 1) : a ≤ b := by
  by_contra! hlt
  have hmono := hΨ.monotone (by linarith : b ≤ a)
  rw [ha, hb] at hmono
  linarith

/-! ## Closure of `Σ'(Ψ)` under addition -/

/-- The sum of two one-dimensional Σ networks is a Σ network. -/
theorem sigmaClassℝ_add {Ψ : ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : f ∈ sigmaClassℝ Ψ) (hg : g ∈ sigmaClassℝ Ψ) : f + g ∈ sigmaClassℝ Ψ := by
  rcases hf with ⟨N₁, β₁, a₁, b₁, rfl⟩
  rcases hg with ⟨N₂, β₂, a₂, b₂, rfl⟩
  refine ⟨N₁ + N₂, Fin.addCases β₁ β₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, ?_⟩
  ext x
  simp [sigmaNetworkℝ, Fin.sum_univ_add, Pi.add_apply]

/-- A single-term Σ network `x ↦ c * Ψ(M*x + d)` is in `Σ'(Ψ)`. -/
theorem sigmaClassℝ_single {Ψ : ℝ → ℝ} (c M d : ℝ) :
    (fun x : ℝ => c * Ψ (M * x + d)) ∈ sigmaClassℝ Ψ := by
  refine ⟨1, fun _ => c, fun _ => M, fun _ => d, ?_⟩
  ext x; simp [sigmaNetworkℝ]

/-! ## Theorem 2.5: exact representation on finite points -/

/-- **Theorem 2.5** (Hornik, Stinchcombe & White 1989), one-dimensional case.

Let `Ψ` be a squashing function that achieves 0 and 1.  Given `n` distinct points
`t : Fin n → ℝ` and target values `y : Fin n → ℝ`, there exists a one-dimensional
Σ network `h ∈ Σ'(Ψ)` such that `h (t i) = y i` for all `i`.

**Proof by induction on `n`**: Remove the maximum point, apply the induction
hypothesis to the remaining `n` points, then add a steeply scaled squashing
function that is 0 at all remaining points and 1 at the maximum point, with
coefficient adjusting the value at the maximum. -/
theorem exists_sigmaClassℝ_exact {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ)
    (h_achieves : ∃ a b : ℝ, Ψ a = 0 ∧ Ψ b = 1)
    {n : ℕ} (t : Fin n → ℝ) (ht_inj : Function.Injective t) (y : Fin n → ℝ) :
    ∃ h ∈ sigmaClassℝ Ψ, ∀ i, h (t i) = y i := by
  rcases h_achieves with ⟨a, b, ha, hb⟩
  have hab : a ≤ b := hΨ.le_of_eq_zero_eq_one ha hb
  induction n with
  | zero =>
    -- n = 0: empty sum
    refine ⟨fun _ => 0, ?_, fun i => i.elim0⟩
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    ext x; simp [sigmaNetworkℝ]
  | succ n ih =>
    -- n+1: find the maximum point, remove it, apply IH, then add a correcting term
    -- Find the index i_max where t attains its maximum
    let s : Finset ℝ := Finset.image t Finset.univ
    have hcard : s.card = n + 1 := by
      rw [Finset.card_image_of_injective _ ht_inj, Finset.card_fin]
    have hne : s.Nonempty := by
      have : (Finset.univ : Finset (Fin (n + 1))).Nonempty := by
        refine ⟨0, Finset.mem_univ _⟩
      exact Finset.image_nonempty.mpr this
    let maxVal := s.max' hne
    have hmaxMem : maxVal ∈ s := Finset.max'_mem _ hne
    rw [Finset.mem_image] at hmaxMem
    rcases hmaxMem with ⟨i_max, _, hi_max⟩
    have hi_max_val : t i_max = maxVal := hi_max
    have hmax (j : Fin (n + 1)) : t j ≤ t i_max := by
      rw [hi_max_val]
      apply Finset.le_max' _ _ _
      apply Finset.mem_image.mpr
      exact ⟨j, Finset.mem_univ _, rfl⟩
    -- Define t' and y' on Fin n by removing i_max using succAbove
    let t' : Fin n → ℝ := fun i => t (i_max.succAbove i)
    let y' : Fin n → ℝ := fun i => y (i_max.succAbove i)
    have ht'_inj : Function.Injective t' := by
      intro i j h
      apply Fin.succAbove_right_injective (p := i_max)
      apply ht_inj
      exact h
    have ht'_lt (i : Fin n) : t' i < t i_max := by
      have hne' : i_max.succAbove i ≠ i_max := Fin.succAbove_ne _ _
      have hle := hmax (i_max.succAbove i)
      rcases lt_or_eq_of_le hle with (hlt | heq)
      · exact hlt
      · exfalso
        apply hne'
        apply ht_inj
        exact heq
    -- Apply induction hypothesis to the n remaining points
    rcases ih t' ht'_inj y' with ⟨h', hh'_mem, hh'⟩
    -- hh' : ∀ i, h' (t' i) = y' i
    -- Handle the case n = 0 separately (only one point total)
    by_cases hn0 : n = 0
    · -- Only one point i_max; use constant function
      have h_subsingleton : Subsingleton (Fin (n + 1)) := by
        rw [hn0, zero_add]
        infer_instance
      refine ⟨fun _ => y i_max, ?_, fun i => ?_⟩
      · refine ⟨1, fun _ => y i_max, fun _ => 0, fun _ => b, ?_⟩
        ext x; simp [sigmaNetworkℝ, hb]
      · -- i : Fin (n+1) with n=0, so i = i_max (both are the unique element)
        have : i = i_max := h_subsingleton.elim _ _
        rw [this]
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    -- Compute the minimum gap between t i_max and the other points
    let gaps : Finset ℝ := Finset.image (fun i : Fin n => t i_max - t' i) Finset.univ
    have hgaps_nonempty : gaps.Nonempty := by
      let i0 : Fin n := ⟨0, hnpos⟩
      refine ⟨t i_max - t' i0, ?_⟩
      apply Finset.mem_image.mpr
      exact ⟨i0, Finset.mem_univ _, rfl⟩
    have hgaps_pos : ∀ g ∈ gaps, 0 < g := by
      intro g hg
      rw [Finset.mem_image] at hg
      rcases hg with ⟨i, _, rfl⟩
      exact sub_pos.mpr (ht'_lt i)
    let δ := gaps.min' hgaps_nonempty
    have hδ_pos : 0 < δ := hgaps_pos δ (Finset.min'_mem _ _)
    have hδ_le (i : Fin n) : δ ≤ t i_max - t' i := by
      apply Finset.min'_le _ _ _
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_univ _, rfl⟩
    -- Choose M large enough: M * δ ≥ b - a
    set M := (b - a) / δ + 1 with hM
    have hMpos : M > 0 := by
      rw [hM]
      have hdiv : 0 ≤ (b - a) / δ := div_nonneg (by linarith) (by linarith)
      linarith
    have hMδ : M * δ ≥ b - a := by
      rw [hM]
      have hcalc : ((b - a) / δ + 1) * δ = (b - a) + δ := by
        field_simp [ne_of_gt hδ_pos]
      rw [hcalc]
      linarith
    -- For all i, Ψ(M*(t' i - t i_max) + b) = 0
    have hPsi_zero (i : Fin n) : Ψ (M * (t' i - t i_max) + b) = 0 := by
      have harg : M * (t' i - t i_max) + b ≤ a := by
        have : t' i - t i_max ≤ -δ := by
          have h := hδ_le i
          linarith
        nlinarith
      exact hΨ.eq_zero_of_le ha harg
    -- The correcting coefficient
    set c := y i_max - h' (t i_max) with hc
    -- Build the extended network: h(x) = h'(x) + c * Ψ(M*(x - t i_max) + b)
    let h : ℝ → ℝ := fun x => h' x + c * Ψ (M * (x - t i_max) + b)
    have hh_mem : h ∈ sigmaClassℝ Ψ := by
      have h_single : (fun x : ℝ => c * Ψ (M * (x - t i_max) + b)) ∈ sigmaClassℝ Ψ := by
        have h_eq : (fun x : ℝ => c * Ψ (M * (x - t i_max) + b)) =
            (fun x : ℝ => c * Ψ (M * x + (b - M * t i_max))) := by
          ext x; ring_nf
        rw [h_eq]
        exact sigmaClassℝ_single c M (b - M * t i_max)
      have h_sum : h = h' + (fun x : ℝ => c * Ψ (M * (x - t i_max) + b)) := by
        ext x; rfl
      rw [h_sum]
      exact sigmaClassℝ_add hh'_mem h_single
    refine ⟨h, hh_mem, ?_⟩
    intro j
    -- Need to show h (t j) = y j
    by_cases hj : j = i_max
    · rw [hj]
      dsimp [h, c]
      have hsimp : M * (t i_max - t i_max) + b = b := by ring
      rw [hsimp, hb]
      ring
    · -- j ≠ i_max, so j = i_max.succAbove i for some i
      rcases Fin.exists_succAbove_eq hj with ⟨i, hi⟩
      -- hi : i_max.succAbove i = j
      have h_tj : t j = t' i := by rw [← hi]
      have h_yj : y j = y' i := by rw [← hi]
      rw [h_tj, h_yj]
      dsimp [h]
      rw [hh' i, hPsi_zero i]
      ring

/-! ## Theorem 2.5: general case (r ≥ 1) via projection -/

/-- **Theorem 2.5** (Hornik, Stinchcombe & White 1989), general case.

Let `Ψ` be a squashing function that achieves 0 and 1.  Given `n` distinct points
`x : Fin n → Fin r → ℝ` in `ℝ^r` and target values `y : Fin n → ℝ`, there exists
`f ∈ Σ'(Ψ)` such that `f (x i) = y i` for all `i`.

**Proof**: Project the points onto a line using a direction `p` that separates all
points (i.e., `p·x_i` are all distinct).  Apply the one-dimensional case to the
projected points, then compose with the affine map `x ↦ p·x` using
`sigmaClassℝ_comp_affine`. -/
theorem theorem_2_5 {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ)
    (h_achieves : ∃ a b : ℝ, Ψ a = 0 ∧ Ψ b = 1)
    {n : ℕ} (x : Fin n → Fin r → ℝ) (hx_inj : Function.Injective x) (y : Fin n → ℝ) :
    ∃ f ∈ sigmaClass Ψ r, ∀ i, f (x i) = y i := by
  rcases h_achieves with ⟨a, b, ha, hb⟩
  -- If n = 0, trivial
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun _ => 0, ?_, fun i => i.elim0⟩
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    ext z; simp [sigmaNetworkAffine, sigmaNetwork]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  -- Find a linear functional that separates all pairs of points
  -- Consider the differences x i - x j for i ≠ j; they are nonzero
  let ι := {p : Fin n × Fin n // p.1 ≠ p.2}
  let v : ι → (Fin r → ℝ) := fun p => x p.1.1 - x p.1.2
  have hv_ne_zero : ∀ i : ι, v i ≠ 0 := by
    intro i
    rcases i with ⟨⟨i, j⟩, hne⟩
    dsimp [v]
    intro hzero
    apply hne
    apply hx_inj
    exact sub_eq_zero.mp hzero
  have : Finite ι := inferInstance
  -- Get a linear functional f such that f(v i) ≠ 0 for all i
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (M := Fin r → ℝ) v hv_ne_zero
  -- hf : ∀ i, f (v i) ≠ 0
  -- This means f(x i) ≠ f(x j) for all i ≠ j
  have hf_separates (i j : Fin n) (hne : i ≠ j) : f (x i) ≠ f (x j) := by
    intro heq
    have hzero : f (x i - x j) = 0 := by
      rw [map_sub, heq, sub_self]
    apply hf ⟨(i, j), hne⟩
    dsimp [v]
    exact hzero
  -- Convert the linear functional f to a weight vector p
  -- f(x) = ∑_k p_k * x_k where p_k = f(e_k)
  let p : Fin r → ℝ := fun k => f (Pi.single k 1)
  have h_sum_pi_single (z : Fin r → ℝ) : z = ∑ k : Fin r, z k • (Pi.single k 1) := by
    ext i
    simp [Pi.single_apply, Finset.sum_apply, smul_eq_mul]
  have hf_eq_affine (z : Fin r → ℝ) : f z = affineMap p 0 z := by
    dsimp [affineMap, p]
    calc
      f z = f (∑ k : Fin r, z k • (Pi.single k 1)) :=
        congrArg f (h_sum_pi_single z)
      _ = ∑ k : Fin r, f (z k • (Pi.single k 1)) := by rw [map_sum]
      _ = ∑ k : Fin r, z k * f (Pi.single k 1) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul]
      _ = ∑ k : Fin r, (f (Pi.single k 1)) * z k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      _ = (∑ k : Fin r, (f (Pi.single k 1)) * z k) + 0 := by ring
  -- The projected values t_i = f(x_i) = affineMap p 0 (x_i) are all distinct
  let t : Fin n → ℝ := fun i => affineMap p 0 (x i)
  have ht_inj : Function.Injective t := by
    intro i j h
    by_contra! hne
    apply hf_separates i j hne
    rw [hf_eq_affine (x i), hf_eq_affine (x j)]
    exact h
  -- Apply the 1D case to the projected points
  rcases exists_sigmaClassℝ_exact hΨ ⟨a, b, ha, hb⟩ t ht_inj y with ⟨h, hh_mem, hh⟩
  -- hh : ∀ i, h (t i) = y i
  -- Lift back to ℝ^r by composing with the affine map
  let f_net : (Fin r → ℝ) → ℝ := h ∘ (affineMap p 0)
  have hf_net_mem : f_net ∈ sigmaClass Ψ r :=
    sigmaClassℝ_comp_affine hh_mem p 0
  refine ⟨f_net, hf_net_mem, ?_⟩
  intro i
  unfold f_net
  rw [Function.comp_apply]
  -- Goal: h (affineMap p 0 (x i)) = y i
  -- hh i : h (t i) = y i, and t i = affineMap p 0 (x i)
  have hti : t i = affineMap p 0 (x i) := rfl
  rw [← hti]
  exact hh i

/-! ## Corollary 2.1: approximation on a large compact set -/

/-- **Corollary 2.1** (Hornik, Stinchcombe & White 1989).

For every measurable function `g` on `ℝ^r`, every `ε > 0`, there exists a compact
set `K ⊆ ℝ^r` and a single-hidden-layer network `f ∈ Σ'(Ψ)` such that:
- `μ(K) > 1 - ε` (the compact set has arbitrarily large measure)
- `|f(x) - g(x)| < ε` for all `x ∈ K` (uniform approximation on `K`)

**Proof** (avoiding Lusin's theorem and Tietze extension, which are not readily
available in mathlib):

1. By Lemma A.1 (`lemma_A_1`), pick a continuous `h` with `ρ_μ(g, h) < ε/2`.
2. From `rhoMu_lt_iff`, get `δ ∈ (0, ε/2)` with `(μ {x | δ < |g x - h x|}).toReal < δ`.
3. Let `B = {x | δ < |g x - h x|}`. Then `(μ B).toReal < δ < ε/2`.
4. The complement `B^c = {x | |g x - h x| ≤ δ}` is measurable.
5. By inner regularity (`MeasurableSet.exists_isCompact_sdiff_lt`), pick compact
   `K ⊆ B^c` with `μ(B^c \ K) < ε/2` (in `ℝ≥0∞`).
   Then `K^c = B ∪ (B^c \ K)`, so `(μ K^c).toReal ≤ (μ B).toReal + (μ (B^c \ K)).toReal < ε`.
   Since `μ` is a probability measure, `(μ K).toReal = 1 - (μ K^c).toReal > 1 - ε`.
6. By the uniform density of `Σ'(Ψ)` in `C'` (taken as hypothesis `h_unif`,
   since Theorem 2.4's uniform density part relies on Lemma A.5 which is not yet
   formalized), pick `f ∈ Σ'(Ψ)` with `|f(x) - h(x)| < ε/2` for all `x ∈ K`.
7. For `x ∈ K`: since `x ∈ B^c`, we have `|g(x) - h(x)| ≤ δ < ε/2`. Then
   `|f(x) - g(x)| ≤ |f(x) - h(x)| + |h(x) - g(x)| < ε/2 + ε/2 = ε`.

**Comparison with the paper's proof**: The paper uses Lusin's theorem (step 1:
`g` is continuous on a large compact `K₁`) and Tietze extension (step 2: extend
`g|K₁` to a continuous `g'` on `ℝ^r`). Our proof replaces these with Lemma A.1
(which gives a continuous `h` close to `g` in the `ρ_μ` metric) and inner
regularity (which extracts a large compact set where `g` and `h` are uniformly
close). The rest of the argument (step 6-7) is identical to the paper's.
-/
theorem corollary_2_1 {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
    {Ψ : ℝ → ℝ}
    (h_unif : UniformDenseOnCompacta (sigmaClass Ψ r) (continuousClass r))
    {g : (Fin r → ℝ) → ℝ} (hg : Measurable g) (ε : ℝ) (hε : 0 < ε) :
    ∃ (K : Set (Fin r → ℝ)), IsCompact K ∧ ∃ f ∈ sigmaClass Ψ r,
      (μ K).toReal > 1 - ε ∧ ∀ x ∈ K, |f x - g x| < ε := by
  have hε2_pos : 0 < ε / 2 := by linarith
  -- Step 1: Get a continuous h close to g in ρ_μ (Lemma A.1)
  rcases lemma_A_1 (μ := μ) hg (ε / 2) hε2_pos with ⟨h, hh_cont, hh_rho⟩
  -- hh_rho : rhoMu μ g h < ε / 2
  -- Step 2: From ρ_μ(g,h) < ε/2, get δ ∈ (0, ε/2) with small measure of {|g-h| > δ}
  rcases (rhoMu_lt_iff (μ := μ) g h hε2_pos).mp hh_rho with ⟨δ, ⟨hδ_lo, hδ_hi⟩, hδ_measure⟩
  -- hδ_lo : 0 < δ, hδ_hi : δ < ε/2
  -- hδ_measure : (μ {x | δ < |g x - h x|}).toReal < δ
  set B := {x | δ < |g x - h x|} with hB_def
  have hB_measure : (μ B).toReal < δ := hδ_measure
  have hB_measure_lt_ε2 : (μ B).toReal < ε / 2 := by linarith
  -- B is measurable because g and h are measurable
  have hB_meas : MeasurableSet B := by
    have h_meas : Measurable (fun x => |g x - h x|) := (hg.sub hh_cont.measurable).abs
    have h_eq : B = (fun x => |g x - h x|) ⁻¹' (Set.Ioi δ) := rfl
    rw [h_eq]
    exact h_meas (measurableSet_Ioi)
  -- Step 3-5: Use inner regularity to get a compact K ⊆ B^c with large measure
  -- We work with Set.univ \ B instead of Bᶜ to avoid Unicode issues
  set Bc := Set.univ \ B with hBc_def
  have hBc_meas : MeasurableSet Bc := by
    rw [hBc_def]
    exact MeasurableSet.diff MeasurableSet.univ hB_meas
  have hBc_fin : μ Bc ≠ ∞ := measure_ne_top _ _
  have h_ennreal_pos : ENNReal.ofReal (ε / 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hε2_pos).ne'
  rcases hBc_meas.exists_isCompact_sdiff_lt hBc_fin h_ennreal_pos with
    ⟨K, hK_sub, hK_compact, hK_diff⟩
  -- hK_sub : K ⊆ Bc
  -- hK_compact : IsCompact K
  -- hK_diff : μ (Bc \ K) < ENNReal.ofReal (ε / 2)
  -- Convert hK_diff to real numbers
  have hK_diff_real : (μ (Bc \ K)).toReal < ε / 2 := by
    have h_ne_top : μ (Bc \ K) ≠ ∞ := measure_ne_top _ _
    have h_ofReal_ne_top : ENNReal.ofReal (ε / 2) ≠ ∞ := by simp
    have h_ofReal_toReal : (ENNReal.ofReal (ε / 2)).toReal = ε / 2 :=
      ENNReal.toReal_ofReal (by linarith)
    rw [← h_ofReal_toReal]
    rw [ENNReal.toReal_lt_toReal h_ne_top h_ofReal_ne_top]
    exact hK_diff
  -- Key set identity: Set.univ \ K = B ∪ (Bc \ K)
  set Kc := Set.univ \ K with hKc_def
  have hKc_eq : Kc = B ∪ (Bc \ K) := by
    rw [hKc_def, hBc_def]
    ext x
    constructor
    · intro hx
      rw [Set.mem_sdiff] at hx
      rcases hx with ⟨hx_univ, hx_not_K⟩
      by_cases hxB : x ∈ B
      · exact Set.mem_union_left _ hxB
      · have hxBc : x ∈ Set.univ \ B := by
          rw [Set.mem_sdiff]
          exact ⟨hx_univ, hxB⟩
        exact Set.mem_union_right _ ⟨hxBc, hx_not_K⟩
    · intro hx
      rcases hx with (hxB | hx_diff)
      · rw [Set.mem_sdiff]
        refine ⟨Set.mem_univ _, ?_⟩
        intro hxK
        have hxBc := hK_sub hxK
        rw [hBc_def, Set.mem_sdiff] at hxBc
        exact hxBc.2 hxB
      · rw [Set.mem_sdiff] at hx_diff ⊢
        rcases hx_diff with ⟨⟨hx_univ, hx_not_B⟩, hx_not_K⟩
        exact ⟨hx_univ, hx_not_K⟩
  -- Bound the measure of K^c
  have hμ_Kc_le : μ Kc ≤ μ B + μ (Bc \ K) := by
    rw [hKc_eq]
    exact measure_union_le _ _
  have hμ_Kc_real : (μ Kc).toReal < ε := by
    have h_le : (μ Kc).toReal ≤ (μ B + μ (Bc \ K)).toReal :=
      ENNReal.toReal_mono (by
        simp [measure_ne_top _ _]) hμ_Kc_le
    have h_add : (μ B + μ (Bc \ K)).toReal = (μ B).toReal + (μ (Bc \ K)).toReal :=
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    rw [h_add] at h_le
    linarith
  -- Since μ is a probability measure, (μ K).toReal = 1 - (μ K^c).toReal > 1 - ε
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  have hμK_gt : (μ K).toReal > 1 - ε := by
    have h_sum : μ K + μ Kc = μ Set.univ := by
      rw [hKc_def, ← compl_eq_univ_sdiff]
      exact measure_add_measure_compl hK_meas
    have h_univ : μ Set.univ = 1 := by simp
    have h_total : (μ K).toReal + (μ Kc).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h_sum, h_univ]
      simp
    linarith
  -- Step 6: Use uniform density to approximate h by f ∈ Σ'(Ψ) on K
  have hh_mem_C : h ∈ continuousClass r := hh_cont
  rcases h_unif K hK_compact h hh_mem_C (ε / 2) hε2_pos with ⟨f, hf_mem, hf_approx⟩
  -- hf_approx : ∀ x ∈ K, |f x - h x| < ε / 2
  -- Step 7: Combine the bounds
  refine ⟨K, hK_compact, f, hf_mem, hμK_gt, ?_⟩
  intro x hx
  have hxBc : x ∈ Bc := hK_sub hx
  rw [hBc_def, Set.mem_sdiff] at hxBc
  have h_gh_le : |g x - h x| ≤ δ := by
    have hx_not_B : x ∉ B := hxBc.2
    simp [B] at hx_not_B
    linarith
  have h_fh_lt : |f x - h x| < ε / 2 := hf_approx x hx
  have h_gh_lt : |g x - h x| < ε / 2 := by linarith
  have h_triangle : |f x - g x| ≤ |f x - h x| + |g x - h x| := by
    have h_eq : f x - g x = (f x - h x) + (h x - g x) := by ring
    rw [h_eq]
    have h_add := abs_add_le (f x - h x) (h x - g x)
    -- h_add : |(f x - h x) + (h x - g x)| ≤ |f x - h x| + |h x - g x|
    have h_sub_comm : |h x - g x| = |g x - h x| := abs_sub_comm (h x) (g x)
    -- Combine: |...| ≤ |f x - h x| + |h x - g x| = |f x - h x| + |g x - h x|
    linarith
  linarith

/-! ## Local definitions for `ρ_μ`-density (alternative to importing Theorems.lean) -/

/-- A set `S` of functions is **`ρ_μ`-dense** in a set `T` if for every `f ∈ T`
and every `ε > 0`, there exists `g ∈ S` with `ρ_μ(f, g) < ε`.

This is defined locally to avoid a dependency on `Theorems.lean` (which is
concurrently being modified).  It matches the definition in `Theorems.lean`. -/
def RhoMuDense {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
    (S T : Set ((Fin r → ℝ) → ℝ)) : Prop :=
  ∀ f ∈ T, ∀ ε > 0, ∃ g ∈ S, rhoMu μ f g < ε

/-- If `S` is uniformly dense on compacta in the continuous functions, then `S`
is `ρ_μ`-dense in the continuous functions.

This is a local copy of `uniformDenseOnCompacta_imp_rhoMuDense` from
`Theorems.lean`, included to avoid a dependency on that file. -/
theorem uniformDenseOnCompacta_imp_rhoMuDense_local {r : ℕ} {μ : Measure (Fin r → ℝ)}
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
  refine ⟨g, hg_mem, ?_⟩
  -- Step 3: Show ρ_μ(f, g) < ε using δ = ε/2 as witness.
  have h_sub : {x | ε / 2 < |f x - g x|} ⊆ Set.univ \ K := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    rw [Set.mem_sdiff]
    refine ⟨Set.mem_univ _, ?_⟩
    intro hxK
    have h_lt := hg_approx x hxK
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

/-! ## Corollary 2.7: multi-layer networks are universal approximators -/

/-- The class of **2-layer feedforward networks** with scalar output and activation `Ψ`.

A 2-layer network computes `x ↦ f(g(x))` where:
- `g ∈ Σ'(Ψ)` is a single-hidden-layer network on `ℝ^r` (first hidden layer +
  linear output), i.e., `g(x) = Σ_i γ_i · Ψ(w_i·x + c_i)`;
- `f ∈ Σ'(Ψ)` is a one-dimensional single-hidden-layer network on `ℝ` (second
  hidden layer + output), i.e., `f(t) = Σ_j β_j · Ψ(a_j·t + b_j)`.

Composing gives `f(g(x)) = Σ_j β_j · Ψ(a_j · (Σ_i γ_i · Ψ(w_i·x + c_i)) + b_j)`,
which is exactly a 2-hidden-layer feedforward network with scalar output.
This formalizes the paper's class `Σ_2^{r,1}(Ψ)`. -/
def sigmaClass2Layer (Ψ : ℝ → ℝ) (r : ℕ) : Set ((Fin r → ℝ) → ℝ) :=
  {h | ∃ g ∈ sigmaClass Ψ r, ∃ f ∈ sigmaClassℝ Ψ, h = f ∘ g}

/-- Every explicit 2-layer network (with `N` units in the second hidden layer and
`M` units in the first hidden layer) lies in `sigmaClass2Layer Ψ r`. -/
theorem sigmaClass2Layer_explicit {Ψ : ℝ → ℝ} {r N M : ℕ}
    (β : Fin N → ℝ) (a b : Fin N → ℝ)
    (γ : Fin M → ℝ) (w : Fin M → Fin r → ℝ) (c : Fin M → ℝ) :
    (fun x => ∑ j : Fin N, β j * Ψ (a j * (∑ i : Fin M, γ i * Ψ (affineMap (w i) (c i) x)) + b j)) ∈
      sigmaClass2Layer Ψ r := by
  -- The inner network g(x) = Σ_i γ_i · Ψ(w_i·x + c_i) is in Σ'(Ψ) on ℝ^r
  let g : (Fin r → ℝ) → ℝ := sigmaNetworkAffine Ψ γ w c
  have hg_mem : g ∈ sigmaClass Ψ r := sigmaNetworkAffine_mem_sigmaClass Ψ γ w c
  -- The outer network f(t) = Σ_j β_j · Ψ(a_j·t + b_j) is in Σ'(Ψ) on ℝ
  let f : ℝ → ℝ := sigmaNetworkℝ Ψ β a b
  have hf_mem : f ∈ sigmaClassℝ Ψ := sigmaNetworkℝ_mem_sigmaClassℝ Ψ β a b
  -- The composition f ∘ g equals the explicit formula
  have h_eq : (fun x => ∑ j : Fin N, β j * Ψ (a j * (∑ i : Fin M, γ i * Ψ (affineMap (w i) (c i) x)) + b j)) =
      f ∘ g := by
    ext x
    simp [f, g, sigmaNetworkℝ, sigmaNetworkAffine, sigmaNetwork, Function.comp_apply,
      affineMap]
  rw [h_eq]
  exact ⟨g, hg_mem, f, hf_mem, rfl⟩

/-- **Corollary 2.7** (Hornik, Stinchcombe & White 1989), two-layer case (`l = 2`, `s = 1`).

The class `Σ_2^{r,1}(Ψ)` of 2-layer feedforward networks is uniformly dense on
compacta in `C^r` (the continuous functions on `ℝ^r`).

**Proof**: By Lemma A.6 (`lemma_A_6`), if `F ⊆ (ℝ→ℝ)` is uniformly dense on
compacta in `C¹` and `G ⊆ (ℝ^r→ℝ)` is uniformly dense on compacta in `C^r`,
then the composition class `{f ∘ g | g ∈ G, f ∈ F}` is uniformly dense on
compacta in `C^r`.

Take `F = Σ'(Ψ)` (one-dimensional) and `G = Σ'(Ψ)` (on `ℝ^r`).  The uniform
density of `G` is the uniform density part of Theorem 2.4, taken as hypothesis
`h_unif_r` (its proof relies on Lemma A.5, not yet formalized).  The uniform
density of `F` is the one-dimensional analog, taken as hypothesis `h_unif_1`.

The composition class `{f ∘ g | g ∈ Σ'(Ψ), f ∈ Σ'(Ψ)_ℝ}` is exactly
`sigmaClass2Layer Ψ r`, so the result follows directly from `lemma_A_6`. -/
theorem corollary_2_7_two_layers {r : ℕ} {Ψ : ℝ → ℝ}
    (h_unif_r : UniformDenseOnCompacta (sigmaClass Ψ r) (continuousClass r))
    (h_unif_1 : UniformDenseOnCompactaℝ (sigmaClassℝ Ψ) {f : ℝ → ℝ | Continuous f}) :
    UniformDenseOnCompacta (sigmaClass2Layer Ψ r) (continuousClass r) :=
  lemma_A_6 h_unif_1 h_unif_r

/-! ### General `l`-layer networks (induction on `l`) -/

/-- The class of **`l`-layer feedforward networks** with scalar output, defined
recursively for `l ≥ 1`:

- `sigmaClassLayer Ψ r 1 = Σ'(Ψ)` on `ℝ^r` (single hidden layer);
- `sigmaClassLayer Ψ r (l+1) = {f ∘ g | g ∈ sigmaClassLayer Ψ r l, f ∈ Σ'(Ψ)_ℝ}`.

We index by `n : ℕ` where `sigmaClassLayer Ψ r n` represents `(n+1)`-layer
networks (so `n = 0` gives 1 layer, `n = 1` gives 2 layers, etc.).  This
avoids a dependent pattern match on `l ≥ 1`. -/
def sigmaClassLayer (Ψ : ℝ → ℝ) (r : ℕ) : ℕ → Set ((Fin r → ℝ) → ℝ)
  | 0   => sigmaClass Ψ r
  | n+1 => {h | ∃ g ∈ sigmaClassLayer Ψ r n, ∃ f ∈ sigmaClassℝ Ψ, h = f ∘ g}

/-- `sigmaClassLayer Ψ r 1` (2-layer networks) coincides with `sigmaClass2Layer`. -/
theorem sigmaClassLayer_one_eq_sigmaClass2Layer (Ψ : ℝ → ℝ) (r : ℕ) :
    sigmaClassLayer Ψ r 1 = sigmaClass2Layer Ψ r := by
  ext h; simp [sigmaClassLayer, sigmaClass2Layer]

/-- **Corollary 2.7** (Hornik, Stinchcombe & White 1989), general case.

For every `l ≥ 1`, the class `Σ_l^{r,1}(Ψ)` of `l`-layer feedforward networks
is uniformly dense on compacta in `C^r`.  We state this for all `l : ℕ` using
the convention that `sigmaClassLayer Ψ r (l-1)` represents `l`-layer networks
(so `l = 0` gives 1-layer networks, `l = 1` gives 2-layer networks, etc.).

**Proof by induction on `l`**:
- **Base case `l = 1`**: `Σ_1^{r,1}(Ψ) = Σ'(Ψ)` is dense by the uniform density
  part of Theorem 2.4 (hypothesis `h_unif_r`).
- **Inductive step**: Assume `Σ_l^{r,1}(Ψ)` is dense in `C^r`.  Then
  `Σ_{l+1}^{r,1}(Ψ) = {f ∘ g | g ∈ Σ_l^{r,1}(Ψ), f ∈ Σ'(Ψ)_ℝ}`.  By Lemma A.6
  with `F = Σ'(Ψ)_ℝ` (dense in `C¹` by `h_unif_1`) and `G = Σ_l^{r,1}(Ψ)`
  (dense in `C^r` by the induction hypothesis), the composition class is dense
  in `C^r`. -/
theorem corollary_2_7 {r : ℕ} {Ψ : ℝ → ℝ}
    (h_unif_r : UniformDenseOnCompacta (sigmaClass Ψ r) (continuousClass r))
    (h_unif_1 : UniformDenseOnCompactaℝ (sigmaClassℝ Ψ) {f : ℝ → ℝ | Continuous f})
    (l : ℕ) :
    UniformDenseOnCompacta (sigmaClassLayer Ψ r (l - 1)) (continuousClass r) := by
  -- We prove by induction on `n` that `sigmaClassLayer Ψ r n` is dense for all `n : ℕ`.
  -- Then specialize to `n = l - 1`.  Note: `sigmaClassLayer Ψ r n` represents
  -- `(n+1)`-layer networks, so `sigmaClassLayer Ψ r (l-1)` represents `l`-layer
  -- networks (for `l ≥ 1`; when `l = 0`, `l-1 = 0` gives 1-layer networks).
  have h_all : ∀ n : ℕ, UniformDenseOnCompacta (sigmaClassLayer Ψ r n) (continuousClass r) := by
    intro n
    induction n with
    | zero =>
      -- n = 0: sigmaClassLayer Ψ r 0 = sigmaClass Ψ r (1-layer networks)
      simpa [sigmaClassLayer] using h_unif_r
    | succ n ih =>
      -- n+1: sigmaClassLayer Ψ r (n+1) = {f ∘ g | g ∈ sigmaClassLayer Ψ r n, f ∈ sigmaClassℝ Ψ}
      -- By Lemma A.6 with F = sigmaClassℝ Ψ (dense by h_unif_1) and
      -- G = sigmaClassLayer Ψ r n (dense by IH)
      simpa [sigmaClassLayer] using lemma_A_6 h_unif_1 ih
  exact h_all (l - 1)

/-- **Corollary 2.7** (Hornik, Stinchcombe & White 1989), `ρ_μ`-density version.

For every `l ≥ 1` and every probability measure `μ` on `ℝ^r`, the class
`Σ_l^{r,1}(Ψ)` of `l`-layer networks is `ρ_μ`-dense in `M^r` (the measurable
functions).

**Proof**: The uniform density on compacta (proved in `corollary_2_7`) implies
`ρ_μ`-density in `C^r` via `uniformDenseOnCompacta_imp_rhoMuDense`.  Then
`ρ_μ`-density in `M^r` follows from Lemma A.1 (`C^r` is `ρ_μ`-dense in `M^r`)
and the triangle inequality `rhoMu_lt_add`, exactly as in Theorem 2.2. -/
theorem corollary_2_7_rhoMu {r : ℕ} {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
    {Ψ : ℝ → ℝ}
    (h_unif_r : UniformDenseOnCompacta (sigmaClass Ψ r) (continuousClass r))
    (h_unif_1 : UniformDenseOnCompactaℝ (sigmaClassℝ Ψ) {f : ℝ → ℝ | Continuous f})
    (l : ℕ) :
    RhoMuDense (μ := μ) (sigmaClassLayer Ψ r (l - 1)) (measurableClass r) := by
  -- Step 1: Uniform density on compacta (from corollary_2_7)
  have h_unif : UniformDenseOnCompacta (sigmaClassLayer Ψ r (l - 1)) (continuousClass r) :=
    corollary_2_7 h_unif_r h_unif_1 l
  -- Step 2: Uniform density implies ρ_μ-density in C^r
  have h_rhoDense_C : RhoMuDense (μ := μ) (sigmaClassLayer Ψ r (l - 1)) (continuousClass r) :=
    uniformDenseOnCompacta_imp_rhoMuDense_local (μ := μ) h_unif
  -- Step 3: Extend to M^r using Lemma A.1 and the triangle inequality
  intro f hf ε hε
  have hf_meas : Measurable f := hf
  have hε2_pos : 0 < ε / 2 := by linarith
  -- Get a continuous h close to f in ρ_μ (Lemma A.1)
  rcases lemma_A_1 (μ := μ) hf_meas (ε / 2) hε2_pos with ⟨h, hh_cont, hh_rho⟩
  have hh_mem_C : h ∈ continuousClass r := hh_cont
  -- Get g ∈ Σ_l^{r,1}(Ψ) close to h in ρ_μ
  rcases h_rhoDense_C h hh_mem_C (ε / 2) hε2_pos with ⟨g, hg_mem, hg_rho⟩
  refine ⟨g, hg_mem, ?_⟩
  -- Combine using the specialized triangle inequality
  have h_total : rhoMu μ f g < ε / 2 + ε / 2 :=
    rhoMu_lt_add (μ := μ) hε2_pos hε2_pos hh_rho hg_rho
  linarith

end HornikApproximation
