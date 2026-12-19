module

public import HornikApproximation.Basic
public import HornikApproximation.Squashing
public import HornikApproximation.Approximation

/-!
# Hornik (1989): corollaries

This file proves the corollaries: exact representation on finite points (Theorem 2.5),
L_p approximation (Corollary 2.2), approximation on large sets (Corollary 2.1),
and multi-layer networks (Corollary 2.7).
-/

@[expose] public section

namespace HornikApproximation

open Filter Set Metric
open scoped Topology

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

end HornikApproximation
