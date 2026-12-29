module

public import LeshnoNonpolynomial.Theorems

/-!
# ReLU activations: exact piecewise-linear representation and universal approximation

This file proves that **ReLU networks are universal approximators in one
dimension, unconditionally** (no ridge-density hypothesis needed for `n = 1`),
by a direct construction that avoids the mollification argument of the paper's
Steps 4–7:

1. Every affine function lies in `Σ₁(relu)` (`affine_mem_networkSpan1_relu`):
   constants via zero weights (`c = relu(c) − relu(−c)`) and the identity via
   `x = relu(x) − relu(−x)`.
2. The piecewise-linear interpolant through nodes `(tⱼ, vⱼ)` has the exact
   ReLU-basis representation
   `L(x) = v₀ + s₀·(x − t₀) + Σᵢ (sᵢ − sᵢ₋₁)·relu(x − tᵢ)`
   (`plInterp`), where `sⱼ` are the segment slopes; hence `L ∈ Σ₁(relu)`
   (`plInterp_mem_networkSpan1_relu`).  On each segment `[tⱼ, tⱼ₊₁]` it equals
   `vⱼ + sⱼ·(x − tⱼ)` (`plInterp_eq_on_segment`).
3. Given continuous `g` and `ε > 0`, uniform continuity provides a partition
   fine enough that the interpolant of `g` at the nodes is within `ε` of `g`
   everywhere (`step_relu_dense`).

We also verify that ReLU satisfies the paper's hypothesis (`not_isPolynomial_relu`)
and lift the result to `ℝ^n` via Step 2 (`theorem_relu_multivariate`, conditional
on the ridge-density hypothesis `hridge` as before).
-/

@[expose] public section

namespace LeshnoNonpolynomial

open Set Filter Polynomial
open scoped Topology ContDiff BigOperators

/-- The rectified linear unit activation `relu(x) = max x 0`. -/
def relu (x : ℝ) : ℝ := max x 0

theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_left hx

theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_right hx

/-- ReLU is continuous (hence in the paper's class `M`). -/
theorem continuous_relu : Continuous relu :=
  continuous_id.max continuous_const

/-- The identity `relu(x) − relu(−x) = x`. -/
theorem relu_sub_relu_neg (x : ℝ) : relu x - relu (-x) = x := by
  rcases le_total 0 x with hx | hx
  · rw [relu_of_nonneg hx, relu_of_nonpos (neg_nonpos.mpr hx)]
    simp
  · rw [relu_of_nonpos hx, relu_of_nonneg (neg_nonneg.mpr hx)]
    simp

/-- ReLU is not a polynomial: it vanishes on `(-∞, 0]` (infinitely many roots)
but `relu 1 = 1 ≠ 0`. -/
theorem not_isPolynomial_relu : ¬ IsPolynomial relu := by
  intro h
  rcases h with ⟨p, hp⟩
  have hroots : {x : ℝ | p.IsRoot x}.Infinite := by
    apply Set.Infinite.mono ?_ (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 0))
    intro x hx
    change p.eval x = 0
    rw [← hp x]
    exact relu_of_nonpos (by linarith [hx.2])
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p hroots
  have h1 := hp 1
  rw [hp0] at h1
  norm_num [relu] at h1

/-! ## Affine functions lie in `Σ₁(relu)` -/

/-- Every constant function lies in `Σ₁(relu)`: with zero weight,
`relu(0·x + c) = relu(c)`, and `c = relu(c) − relu(−c)`. -/
theorem constant_mem_networkSpan1_relu (c : ℝ) : (fun _ : ℝ => c) ∈ networkSpan1 relu := by
  have hgen1 : (fun _ : ℝ => relu c) ∈ networkSpan1 relu := by
    have heq : networkFun1 relu 0 c = (fun _ : ℝ => relu c) := by
      ext x; simp [networkFun1]
    rw [← heq]
    exact networkFun1_mem_networkSpan1 relu 0 c
  have hgen2 : (fun _ : ℝ => relu (-c)) ∈ networkSpan1 relu := by
    have heq : networkFun1 relu 0 (-c) = (fun _ : ℝ => relu (-c)) := by
      ext x; simp [networkFun1]
    rw [← heq]
    exact networkFun1_mem_networkSpan1 relu 0 (-c)
  have hsub := Submodule.sub_mem _ hgen1 hgen2
  have heq : (fun _ : ℝ => relu c) - (fun _ : ℝ => relu (-c)) = (fun _ : ℝ => c) := by
    ext x
    simp [Pi.sub_apply, relu_sub_relu_neg]
  rwa [heq] at hsub

/-- The identity function lies in `Σ₁(relu)`: `x = relu(x) − relu(−x)`. -/
theorem id_mem_networkSpan1_relu : (fun x : ℝ => x) ∈ networkSpan1 relu := by
  have hsub := Submodule.sub_mem _
    (networkFun1_mem_networkSpan1 relu 1 0) (networkFun1_mem_networkSpan1 relu (-1) 0)
  have heq : networkFun1 relu 1 0 - networkFun1 relu (-1) 0 = (fun x : ℝ => x) := by
    ext x
    simp [networkFun1, Pi.sub_apply, relu_sub_relu_neg]
  rwa [heq] at hsub

/-- Every affine function `x ↦ a + b·x` lies in `Σ₁(relu)`. -/
theorem affine_mem_networkSpan1_relu (a b : ℝ) : (fun x : ℝ => a + b * x) ∈ networkSpan1 relu := by
  have hconst := constant_mem_networkSpan1_relu a
  have hb := Submodule.smul_mem _ b id_mem_networkSpan1_relu
  have heq1 : b • (fun x : ℝ => x) = (fun x : ℝ => b * x) := by
    ext x; simp [Pi.smul_apply, smul_eq_mul]
  rw [heq1] at hb
  have hadd := Submodule.add_mem _ hconst hb
  have heq2 : (fun _ : ℝ => a) + (fun x : ℝ => b * x) = (fun x : ℝ => a + b * x) := by
    ext x; simp [Pi.add_apply]
  rwa [heq2] at hadd

/-! ## The piecewise-linear interpolant in the ReLU basis -/

/-- The slope of segment `j` of the interpolant through `(tⱼ, vⱼ)`. -/
noncomputable def plSlope (t v : ℕ → ℝ) (j : ℕ) : ℝ :=
  (v (j + 1) - v j) / (t (j + 1) - t j)

/-- The piecewise-linear interpolant through the nodes `(tⱼ, vⱼ)` for
`j = 0, ..., m`, written exactly in the ReLU basis: an affine part plus one
ReLU kink `relu(x − tᵢ)` per interior node, with coefficient the slope jump
`sᵢ − sᵢ₋₁`. -/
noncomputable def plInterp (t v : ℕ → ℝ) (m : ℕ) : ℝ → ℝ :=
  fun x => v 0 + plSlope t v 0 * (x - t 0) +
    ∑ i ∈ Finset.Ico 1 m, (plSlope t v i - plSlope t v (i - 1)) * relu (x - t i)

/-- The affine function that agrees with `plInterp` on the segment
`[tⱼ, tⱼ₊₁]`: the same formula with `relu(x − tᵢ)` replaced by `x − tᵢ` for
`i ≤ j` (and the later kinks not yet active). -/
noncomputable def plAffine (t v : ℕ → ℝ) (j : ℕ) : ℝ → ℝ :=
  fun x => v 0 + plSlope t v 0 * (x - t 0) +
    ∑ i ∈ Finset.Ico 1 (j + 1), (plSlope t v i - plSlope t v (i - 1)) * (x - t i)

/-- The interpolant lies in `Σ₁(relu)`: its affine part does
(`affine_mem_networkSpan1_relu`) and each kink term is a scalar multiple of
the generator `relu(1·x + (−tᵢ))`. -/
theorem plInterp_mem_networkSpan1_relu (t v : ℕ → ℝ) (m : ℕ) :
    plInterp t v m ∈ networkSpan1 relu := by
  have haff : (fun x : ℝ => v 0 + plSlope t v 0 * (x - t 0)) ∈ networkSpan1 relu := by
    have heq : (fun x : ℝ => v 0 + plSlope t v 0 * (x - t 0)) =
        (fun x : ℝ => (v 0 - plSlope t v 0 * t 0) + plSlope t v 0 * x) := by
      ext x; ring
    rw [heq]
    exact affine_mem_networkSpan1_relu _ _
  have hsum : (fun x : ℝ => ∑ i ∈ Finset.Ico 1 m,
      (plSlope t v i - plSlope t v (i - 1)) * relu (x - t i)) ∈ networkSpan1 relu := by
    have heq_sum : (fun x : ℝ => ∑ i ∈ Finset.Ico 1 m,
        (plSlope t v i - plSlope t v (i - 1)) * relu (x - t i)) =
        ∑ i ∈ Finset.Ico 1 m, (fun x : ℝ =>
          (plSlope t v i - plSlope t v (i - 1)) * relu (x - t i)) := by
      ext x; simp [Finset.sum_apply]
    rw [heq_sum]
    apply Submodule.sum_mem
    intro i _
    have heq : (fun x : ℝ => (plSlope t v i - plSlope t v (i - 1)) * relu (x - t i)) =
        (plSlope t v i - plSlope t v (i - 1)) • networkFun1 relu 1 (-t i) := by
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, networkFun1]
      have harg : 1 * x + (-t i) = x - t i := by ring
      rw [harg]
    rw [heq]
    exact Submodule.smul_mem _ _ (networkFun1_mem_networkSpan1 relu 1 (-t i))
  have heq : plInterp t v m = (fun x : ℝ => v 0 + plSlope t v 0 * (x - t 0)) +
      (fun x : ℝ => ∑ i ∈ Finset.Ico 1 m,
        (plSlope t v i - plSlope t v (i - 1)) * relu (x - t i)) := by
    ext x; simp [plInterp, Pi.add_apply]
  rw [heq]
  exact Submodule.add_mem _ haff hsum

/-- The affine representative satisfies `plAffine t v j x = vⱼ + sⱼ·(x − tⱼ)`
for **all** `x` — the telescoping of the slope jumps. -/
theorem plAffine_eq (ht : StrictMono t) (v : ℕ → ℝ) (j : ℕ) (x : ℝ) :
    plAffine t v j x = v j + plSlope t v j * (x - t j) := by
  induction j with
  | zero =>
      simp [plAffine, plSlope]
  | succ j ih =>
      calc
        plAffine t v (j + 1) x =
            plAffine t v j x + (plSlope t v (j + 1) - plSlope t v j) * (x - t (j + 1)) := by
          unfold plAffine
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1)]
          simp only [Nat.add_sub_cancel]
          ring
        _ = (v j + plSlope t v j * (x - t j)) +
            (plSlope t v (j + 1) - plSlope t v j) * (x - t (j + 1)) := by rw [ih]
        _ = v (j + 1) + plSlope t v (j + 1) * (x - t (j + 1)) := by
          unfold plSlope
          have hne : t (j + 1) - t j ≠ 0 :=
            sub_ne_zero.mpr (ht (Nat.lt_succ_self j)).ne'
          field_simp [hne]
          ring

/-- On the segment `[tⱼ, tⱼ₊₁]` (with `j < m`), the interpolant equals its
affine representative: the kinks at `tᵢ` for `i ≤ j` are active
(`relu(x − tᵢ) = x − tᵢ`) and those for `i > j` are not (`relu(x − tᵢ) = 0`). -/
theorem plInterp_eq_plAffine (ht : StrictMono t) (v : ℕ → ℝ) {m j : ℕ} (hj : j < m)
    {x : ℝ} (hx : x ∈ Set.Icc (t j) (t (j + 1))) :
    plInterp t v m x = plAffine t v j x := by
  unfold plInterp plAffine
  rw [← Finset.sum_Ico_consecutive
    (f := fun i => (plSlope t v i - plSlope t v (i - 1)) * relu (x - t i))
    (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ m)]
  have h1 : ∑ i ∈ Finset.Ico 1 (j + 1), (plSlope t v i - plSlope t v (i - 1)) * relu (x - t i) =
      ∑ i ∈ Finset.Ico 1 (j + 1), (plSlope t v i - plSlope t v (i - 1)) * (x - t i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Ico] at hi
    have htix : t i ≤ x := le_trans (ht.monotone (by omega : i ≤ j)) hx.1
    rw [relu_of_nonneg (sub_nonneg.mpr htix)]
  have h2 : ∑ i ∈ Finset.Ico (j + 1) m, (plSlope t v i - plSlope t v (i - 1)) * relu (x - t i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hxti : x ≤ t i := le_trans hx.2 (ht.monotone (by omega : j + 1 ≤ i))
    rw [relu_of_nonpos (sub_nonpos.mpr hxti)]
    simp
  rw [h1, h2]
  ring

/-- **Segment identity**: on `[tⱼ, tⱼ₊₁]` the interpolant is the affine
function `vⱼ + sⱼ·(x − tⱼ)` through the nodes. -/
theorem plInterp_eq_on_segment (ht : StrictMono t) (v : ℕ → ℝ) {m j : ℕ} (hj : j < m)
    {x : ℝ} (hx : x ∈ Set.Icc (t j) (t (j + 1))) :
    plInterp t v m x = v j + plSlope t v j * (x - t j) := by
  rw [plInterp_eq_plAffine ht v hj hx, plAffine_eq ht v j x]

/-- The interpolant passes through every node: `L(tⱼ) = vⱼ` for `j ≤ m`. -/
theorem plInterp_apply_node (ht : StrictMono t) (v : ℕ → ℝ) {m j : ℕ} (hj : j ≤ m) :
    plInterp t v m (t j) = v j := by
  cases j with
  | zero =>
      unfold plInterp
      have hsum : ∑ i ∈ Finset.Ico 1 m,
          (plSlope t v i - plSlope t v (i - 1)) * relu (t 0 - t i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_Ico] at hi
        have h : t 0 ≤ t i := ht.monotone (by omega : 0 ≤ i)
        rw [relu_of_nonpos (sub_nonpos.mpr h)]
        simp
      rw [hsum]
      simp [plSlope]
  | succ j =>
      have hjm : j < m := by omega
      have hx : t (j + 1) ∈ Set.Icc (t j) (t (j + 1)) :=
        ⟨ht.monotone (Nat.le_succ j), le_refl _⟩
      rw [plInterp_eq_on_segment ht v hjm hx]
      unfold plSlope
      have hne : t (j + 1) - t j ≠ 0 :=
        sub_ne_zero.mpr (ht (Nat.lt_succ_self j)).ne'
      field_simp [hne] ; ring

/-! ## Universal approximation by ReLU networks in one dimension -/

/-- **ReLU networks are universal approximators in `C(ℝ)`, unconditionally.**
Given continuous `g`, a compact `K`, and `ε > 0`, we interpolate `g` at the
nodes of a partition of an interval containing `K` fine enough that `g` varies
by less than `ε/2` on each segment; the interpolant lies in `Σ₁(relu)` and is
within `ε` of `g` on `K`. -/
theorem step_relu_dense :
    UniformDenseOnCompacta1 (networkSpan1 relu : Set (ℝ → ℝ)) continuousClass1 := by
  intro K hK g hg ε hε
  by_cases hKne : K.Nonempty
  · rcases hK.bddAbove with ⟨b, hb⟩
    rcases hK.bddBelow with ⟨a, ha⟩
    have hKsub : K ⊆ Set.Icc a b := fun x hx => ⟨ha hx, hb hx⟩
    by_cases hab : a < b
    · have hba_pos : 0 < b - a := sub_pos.mpr hab
      have hUC := isCompact_Icc.uniformContinuousOn_of_continuous
        (hg.continuousOn (s := Set.Icc a b))
      rw [Metric.uniformContinuousOn_iff] at hUC
      rcases hUC (ε / 2) (by linarith) with ⟨δ, hδ_pos, hδ⟩
      obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
      have hm_pos : 0 < (m : ℝ) :=
        lt_of_le_of_lt (div_nonneg hba_pos.le hδ_pos.le) hm
      have hmesh : (b - a) / (m : ℝ) < δ := by
        rw [div_lt_iff₀ hm_pos]
        have hm' := (div_lt_iff₀ hδ_pos).mp hm
        simpa [mul_comm] using hm'
      set η := (b - a) / (m : ℝ) with hη
      have hη_pos : 0 < η := div_pos hba_pos hm_pos
      have hm1 : 1 ≤ m := by
        by_contra! h
        have hm0 : m = 0 := by omega
        subst hm0
        simp at hm_pos
      let t : ℕ → ℝ := fun j => a + (j : ℝ) * η
      have ht_strict : StrictMono t := by
        apply strictMono_nat_of_lt_succ
        intro j
        dsimp [t]
        push_cast
        nlinarith
      have ht0 : t 0 = a := by simp [t]
      have htm : t m = b := by
        dsimp [t]
        rw [hη]
        field_simp [ne_of_gt hm_pos] ; ring
      have hseg_len (j : ℕ) : t (j + 1) - t j = η := by
        dsimp [t]
        push_cast
        ring
      let v : ℕ → ℝ := fun j => g (t j)
      have h_error (j : ℕ) (hj : j < m) {x : ℝ} (hx_seg : x ∈ Set.Icc (t j) (t (j + 1)))
          (hx_ab : x ∈ Set.Icc a b) : |v j + plSlope t v j * (x - t j) - g x| < ε := by
        have h_tj_mem : t j ∈ Set.Icc a b := by
          constructor
          · dsimp [t]
            have : 0 ≤ (j : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη_pos.le
            linarith
          · rw [← htm]
            exact ht_strict.monotone (by omega : j ≤ m)
        have h_tj1_mem : t (j + 1) ∈ Set.Icc a b := by
          constructor
          · dsimp [t]
            have : 0 ≤ ((j + 1 : ℕ) : ℝ) * η :=
              mul_nonneg (Nat.cast_nonneg _) hη_pos.le
            linarith
          · rw [← htm]
            exact ht_strict.monotone (by omega : j + 1 ≤ m)
        have hx_dist : |x - t j| ≤ η := by
          rw [abs_le]
          have hlen := hseg_len j
          constructor <;> linarith [hx_seg.1, hx_seg.2]
        have hdist_tj_x : dist (t j) x < δ := by
          rw [Real.dist_eq, abs_sub_comm]
          linarith
        have hg_uc1 := hδ (t j) h_tj_mem x hx_ab hdist_tj_x
        rw [Real.dist_eq] at hg_uc1
        have hdist_tj_tj1 : dist (t (j + 1)) (t j) < δ := by
          rw [Real.dist_eq, hseg_len j, abs_of_pos hη_pos]
          exact hmesh
        have hg_uc2 := hδ (t (j + 1)) h_tj1_mem (t j) h_tj_mem hdist_tj_tj1
        rw [Real.dist_eq] at hg_uc2
        have hs_mul : plSlope t v j * η = v (j + 1) - v j := by
          unfold plSlope
          rw [hseg_len j]
          field_simp [ne_of_gt hη_pos]
        calc
          |v j + plSlope t v j * (x - t j) - g x| =
              |plSlope t v j * (x - t j) + (v j - g x)| := by congr 1; ring
          _ ≤ |plSlope t v j * (x - t j)| + |v j - g x| := abs_add_le _ _
          _ = |plSlope t v j| * |x - t j| + |v j - g x| := by rw [abs_mul]
          _ ≤ |plSlope t v j| * η + |v j - g x| := by
            gcongr
          _ = |plSlope t v j * η| + |v j - g x| := by rw [abs_mul, abs_of_pos hη_pos]
          _ = |v (j + 1) - v j| + |v j - g x| := by rw [hs_mul]
          _ < ε / 2 + ε / 2 := by
            apply add_lt_add
            · dsimp [v]
              exact hg_uc2
            · dsimp [v]
              exact hg_uc1
          _ = ε := by ring
      let L := plInterp t v m
      refine ⟨L, plInterp_mem_networkSpan1_relu t v m, fun x hx => ?_⟩
      have hx_ab : x ∈ Set.Icc a b := hKsub hx
      let j := ⌊(x - a) / η⌋₊
      have hx_nonneg : 0 ≤ (x - a) / η := div_nonneg (sub_nonneg.mpr hx_ab.1) hη_pos.le
      have hj_le : (j : ℝ) ≤ (x - a) / η := Nat.floor_le hx_nonneg
      have hj_lt : (x - a) / η < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hx_div_le : (x - a) / η ≤ (m : ℝ) := by
        have h1 : (x - a) / η ≤ (b - a) / η := by
          gcongr
          exact hx_ab.2
        have h2 : (b - a) / η = (m : ℝ) := by
          rw [hη]
          field_simp [ne_of_gt hba_pos, ne_of_gt hm_pos]
        rwa [h2] at h1
      by_cases hjm : j < m
      · have hx_seg : x ∈ Set.Icc (t j) (t (j + 1)) := by
          constructor
          · have hjs : (j : ℝ) * η ≤ x - a := (le_div_iff₀ hη_pos).mp hj_le
            dsimp [t]
            linarith
          · have hjs : x - a < ((j : ℝ) + 1) * η := (div_lt_iff₀ hη_pos).mp hj_lt
            dsimp [t]
            push_cast
            linarith
        have hLx : L x = v j + plSlope t v j * (x - t j) := by
          rw [show L x = plInterp t v m x from rfl]
          exact plInterp_eq_on_segment ht_strict v hjm hx_seg
        rw [hLx]
        exact h_error j hjm hx_seg hx_ab
      · have hjeq : j = m := by
          have hj_le_m : j ≤ m := by
            have htmp : (j : ℝ) ≤ (m : ℝ) := le_trans hj_le hx_div_le
            exact_mod_cast htmp
          omega
        have hx_b : x = b := by
          have h1 : (m : ℝ) ≤ (x - a) / η := by rwa [hjeq] at hj_le
          have h_eq : (x - a) / η = (m : ℝ) := le_antisymm hx_div_le h1
          have hxa : x - a = (m : ℝ) * η := (div_eq_iff (ne_of_gt hη_pos)).mp h_eq
          have hm_eta : (m : ℝ) * η = b - a := by
            rw [hη]
            field_simp [ne_of_gt hm_pos]
          rw [hm_eta] at hxa
          linarith
        let j' := m - 1
        have hj'_lt : j' < m := by omega
        have hx_seg : x ∈ Set.Icc (t j') (t (j' + 1)) := by
          rw [hx_b]
          have hj'_succ : j' + 1 = m := by omega
          constructor
          · rw [← htm]
            exact ht_strict.monotone (by omega : j' ≤ m)
          · rw [hj'_succ, htm]
        have hLx : L x = v j' + plSlope t v j' * (x - t j') := by
          rw [show L x = plInterp t v m x from rfl]
          exact plInterp_eq_on_segment ht_strict v hj'_lt hx_seg
        rw [hLx]
        exact h_error j' hj'_lt hx_seg hx_ab
    · -- degenerate case a = b: K ⊆ {a}, approximate by the constant g(a)
      have hab_eq : a = b := by
        rcases hKne with ⟨x, hx⟩
        have hle : a ≤ b := le_trans (ha hx) (hb hx)
        linarith
      refine ⟨fun _ => g a, constant_mem_networkSpan1_relu (g a), fun x hx => ?_⟩
      have hx_a : x = a := by
        have hx' := hKsub hx
        rw [← hab_eq] at hx'
        exact le_antisymm hx'.2 hx'.1
      simp [hx_a, hε]
  · -- K empty: any network function works vacuously
    refine ⟨0, (networkSpan1 relu).zero_mem, fun x hx => ?_⟩
    exact absurd ⟨x, hx⟩ hKne

/-- **ReLU networks are universal approximators on `ℝ^n`** (for `n ≥ 1`),
conditional on the same ridge-density hypothesis `hridge` as the smooth case:
Step 2 lifts the one-dimensional result `step_relu_dense` to `ℝ^n`. -/
theorem theorem_relu_multivariate {n : ℕ}
    (hridge : UniformDenseOnCompacta (ridgeClass (n := n) : Set ((Fin n → ℝ) → ℝ))
      continuousClass) :
    UniformDenseOnCompacta (networkSpan (n := n) relu : Set ((Fin n → ℝ) → ℝ))
      continuousClass :=
  step2_reduction hridge step_relu_dense

end LeshnoNonpolynomial
