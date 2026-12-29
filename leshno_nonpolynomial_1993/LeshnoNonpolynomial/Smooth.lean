module

public import LeshnoNonpolynomial.Util

/-!
# Step 3: smooth nonpolynomial activations are universal in one dimension

This file formalizes Step 3 of the proof of Theorem 1 of

* M. Leshno, V. Ya. Lin, A. Pinkus, and S. Schocken,
  *Multilayer Feedforward Networks With a Nonpolynomial Activation Function
  Can Approximate Any Function*, Neural Networks 6 (1993), 861–867,

together with the calculus fact it relies on (a smooth function whose
iterated derivative of some order vanishes identically is a polynomial).

**Step 3** states: if `σ ∈ C^∞(ℝ)` is not a polynomial, then `Σ₁(σ)` is dense
in `C(ℝ)`.  The argument:

1. Difference quotients in the weight `w` lie in `Σ₁(σ)`, and converge
   uniformly on compacta to the derivative in `w`.  Iterating, every function
   `x ↦ x^k · σ^(k)(w·x + θ)` lies in the closure `Σ̅₁` (`closureUC_iteratedDeriv_monomial`).
2. Since `σ` is not a polynomial, no iterated derivative `σ^(k)` vanishes
   identically (`iteratedDeriv_ne_zero_of_not_isPolynomial`); evaluating at
   `w = 0` and a point `θ_k` with `σ^(k)(θ_k) ≠ 0` shows every monomial
   `x ↦ x^k` lies in `Σ̅₁`, hence so does every polynomial (`closureUC_poly_eval`).
3. Weierstrass' theorem (`exists_polynomial_near_of_continuousOn`) then gives
   density of `Σ₁(σ)` in `C(ℝ)` (`step3_smooth_dense`).
-/

@[expose] public section

namespace LeshnoNonpolynomial

open Set Filter Polynomial
open scoped Topology ContDiff

/-- Coercion of a natural number into the `ContDiff` order is below `∞`. -/
private theorem coe_nat_lt_infty (m : ℕ) : (↑m : ℕ∞ω) < ∞ :=
  WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)

/-- Coercion of a natural number into the `ContDiff` order is at most `∞`. -/
private theorem coe_nat_le_infty (m : ℕ) : (↑m : ℕ∞ω) ≤ ∞ :=
  (coe_nat_lt_infty m).le

/-! ## `closureUC` is a subspace, and closed under uniform limits -/

/-- Every member of `S` lies in its uniform-on-compacta closure. -/
theorem closureUC.of_mem {S : Submodule ℝ (ℝ → ℝ)} {g : ℝ → ℝ} (hg : g ∈ S) : closureUC S g :=
  fun _ _ ε hε => ⟨g, hg, fun _ _ => by simp [hε]⟩

/-- The zero function lies in the closure of any submodule. -/
theorem closureUC.zero {S : Submodule ℝ (ℝ → ℝ)} : closureUC S (fun _ : ℝ => (0 : ℝ)) :=
  closureUC.of_mem S.zero_mem

/-- The uniform-on-compacta closure of a submodule is closed under addition. -/
theorem closureUC.add {S : Submodule ℝ (ℝ → ℝ)} {g₁ g₂ : ℝ → ℝ}
    (h₁ : closureUC S g₁) (h₂ : closureUC S g₂) : closureUC S (g₁ + g₂) := by
  intro K hK ε hε
  rcases h₁ K hK (ε / 2) (by linarith) with ⟨f₁, hf₁, h₁'⟩
  rcases h₂ K hK (ε / 2) (by linarith) with ⟨f₂, hf₂, h₂'⟩
  refine ⟨f₁ + f₂, S.add_mem hf₁ hf₂, fun x hx => ?_⟩
  have h₁x := h₁' x hx
  have h₂x := h₂' x hx
  calc
    |(f₁ + f₂) x - (g₁ + g₂) x| = |(f₁ x - g₁ x) + (f₂ x - g₂ x)| := by
      simp only [Pi.add_apply]
      congr 1
      ring
    _ ≤ |f₁ x - g₁ x| + |f₂ x - g₂ x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h₁x h₂x
    _ = ε := by ring

/-- The uniform-on-compacta closure of a submodule is closed under scalar
multiplication. -/
theorem closureUC.smul {S : Submodule ℝ (ℝ → ℝ)} (c : ℝ) {g : ℝ → ℝ}
    (h : closureUC S g) : closureUC S (c • g) := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_smul]
    exact closureUC.zero
  intro K hK ε hε
  rcases h K hK (ε / |c|) (div_pos hε (abs_pos.mpr hc)) with ⟨f, hf, h'⟩
  refine ⟨c • f, S.smul_mem c hf, fun x hx => ?_⟩
  have hx' := h' x hx
  calc
    |(c • f) x - (c • g) x| = |c| * |f x - g x| := by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
    _ < |c| * (ε / |c|) := mul_lt_mul_of_pos_left hx' (abs_pos.mpr hc)
    _ = ε := by field_simp [abs_ne_zero.mpr hc]

/-- The uniform-on-compacta closure of a submodule is closed under subtraction. -/
theorem closureUC.sub {S : Submodule ℝ (ℝ → ℝ)} {g₁ g₂ : ℝ → ℝ}
    (h₁ : closureUC S g₁) (h₂ : closureUC S g₂) : closureUC S (g₁ - g₂) := by
  have heq : g₁ - g₂ = g₁ + (-1 : ℝ) • g₂ := by ext x; simp [sub_eq_add_neg]
  rw [heq]
  exact closureUC.add h₁ (closureUC.smul (-1) h₂)

/-- The uniform-on-compacta closure of a submodule is closed under finite sums. -/
theorem closureUC.finset_sum {S : Submodule ℝ (ℝ → ℝ)} {ι : Type*} (s : Finset ι)
    {g : ι → ℝ → ℝ} (h : ∀ i ∈ s, closureUC S (g i)) :
    closureUC S (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (closureUC.zero (S := S))
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact closureUC.add (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- If `g'` can be approximated uniformly on every compact set, to any accuracy,
by functions that themselves lie in the closure of `S`, then `g'` lies in the
closure of `S`. -/
theorem closureUC.of_approx {S : Submodule ℝ (ℝ → ℝ)} {g' : ℝ → ℝ}
    (h' : ∀ (K : Set ℝ), IsCompact K → ∀ ε > 0,
      ∃ f : ℝ → ℝ, closureUC S f ∧ ∀ x ∈ K, |f x - g' x| < ε) :
    closureUC S g' := by
  intro K hK ε hε
  rcases h' K hK (ε / 2) (by linarith) with ⟨f, hf_cl, hf_approx⟩
  rcases hf_cl K hK (ε / 2) (by linarith) with ⟨f', hf'_mem, hf'_approx⟩
  refine ⟨f', hf'_mem, fun x hx => ?_⟩
  have h1 := hf'_approx x hx
  have h2 := hf_approx x hx
  calc
    |f' x - g' x| = |(f' x - f x) + (f x - g' x)| := by congr 1; ring
    _ ≤ |f' x - f x| + |f x - g' x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

/-! ## Vanishing derivatives imply polynomial -/

/-- If `f` is differentiable and `deriv f = 0` everywhere, then `f` is constant.
Proof by the mean value theorem. -/
theorem eq_const_of_deriv_eq_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hderiv : ∀ x, deriv f x = 0) : ∃ c : ℝ, ∀ x, f x = c := by
  refine ⟨f 0, fun x => ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hxpos : 0 < x
  · rcases exists_deriv_eq_slope f hxpos hf.continuous.continuousOn hf.differentiableOn with
      ⟨c, _, hc_eq⟩
    rw [hderiv c] at hc_eq
    have hzero : (f x - f 0) / (x - 0) = 0 := by linarith
    rcases div_eq_zero_iff.mp hzero with h | h
    · linarith
    · linarith
  · have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hx0
    rcases exists_deriv_eq_slope f hxneg hf.continuous.continuousOn hf.differentiableOn with
      ⟨c, _, hc_eq⟩
    rw [hderiv c] at hc_eq
    have hzero : (f 0 - f x) / (0 - x) = 0 := by linarith
    rcases div_eq_zero_iff.mp hzero with h | h
    · linarith
    · linarith

/-- If `f` is smooth and its `(k+1)`-st iterated derivative vanishes identically,
then `f` is (the evaluation of) a polynomial of degree `≤ k`.

The proof is by induction on `k`: the `(k+1)`-st derivative of `f` is constant
`c` (by `eq_const_of_deriv_eq_zero`), so `g(x) := f(x) - c/(k+1)! · x^(k+1)`
has vanishing `(k+1)`-st derivative and the induction hypothesis applies. -/
theorem exists_polynomial_of_iteratedDeriv_succ_eq_zero (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h : ∀ x, iteratedDeriv (k + 1) f x = 0) :
    ∃ p : Polynomial ℝ, (∀ x, f x = p.eval x) ∧ p.natDegree ≤ k := by
  induction k generalizing f with
  | zero =>
      have hderiv : ∀ x, deriv f x = 0 := by
        intro x
        have hx := h x
        rw [iteratedDeriv_succ, iteratedDeriv_zero] at hx
        exact hx
      rcases eq_const_of_deriv_eq_zero (hf.differentiable (by simp)) hderiv with ⟨c, hc⟩
      refine ⟨Polynomial.C c, fun x => by simp [hc x], ?_⟩
      simp
  | succ k ih =>
      have hderiv : ∀ x, deriv (iteratedDeriv (k + 1) f) x = 0 := by
        intro x
        have hx := h x
        rw [show k + 1 + 1 = (k + 1) + 1 by omega, iteratedDeriv_succ] at hx
        exact hx
      have h_diff : Differentiable ℝ (iteratedDeriv (k + 1) f) :=
        hf.differentiable_iteratedDeriv (k + 1) (coe_nat_lt_infty (k + 1))
      rcases eq_const_of_deriv_eq_zero h_diff hderiv with ⟨c, hc⟩
      set d := c / (Nat.factorial (k + 1) : ℝ) with hd
      let g : ℝ → ℝ := fun x => f x - d * x ^ (k + 1)
      have h_pow : ContDiff ℝ ∞ (fun x : ℝ => d * x ^ (k + 1)) :=
        contDiff_const.mul (contDiff_id.pow (k + 1))
      have hg : ContDiff ℝ ∞ g := hf.sub h_pow
      have hg_iter : ∀ x, iteratedDeriv (k + 1) g x = 0 := by
        intro x
        have hsub : iteratedDeriv (k + 1) g x =
            iteratedDeriv (k + 1) f x - iteratedDeriv (k + 1) (fun x : ℝ => d * x ^ (k + 1)) x := by
          have heq : g = f - (fun x : ℝ => d * x ^ (k + 1)) := by ext y; simp [g]
          rw [heq]
          exact iteratedDeriv_sub (hf.contDiffAt.of_le (coe_nat_le_infty (k + 1))) (h_pow.contDiffAt.of_le (coe_nat_le_infty (k + 1)))
        rw [hsub, hc x]
        rw [iteratedDeriv_const_mul_field d (fun x : ℝ => x ^ (k + 1))]
        rw [iteratedDeriv_pow (k + 1) (k + 1) (x := x)]
        rw [Nat.descFactorial_self (k + 1)]
        simp only [Nat.sub_self, pow_zero, mul_one]
        rw [hd]
        rw [div_mul_cancel₀ c (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1)))]
        simp
      rcases ih hg hg_iter with ⟨p, hp, hp_deg⟩
      refine ⟨p + Polynomial.C d * Polynomial.X ^ (k + 1), ?_, ?_⟩
      · intro x
        have hgx := hp x
        dsimp [g] at hgx
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        linarith
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans hp_deg (Nat.le_succ k)) ?_)
        refine le_trans Polynomial.natDegree_mul_le ?_
        simp

/-- A smooth function that is not a polynomial has, at every order `k`, some
point where the `k`-th iterated derivative is nonzero. -/
theorem iteratedDeriv_ne_zero_of_not_isPolynomial {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσnp : ¬ IsPolynomial σ) (k : ℕ) : ∃ θ : ℝ, iteratedDeriv k σ θ ≠ 0 := by
  by_contra! h
  apply hσnp
  cases k with
  | zero =>
      refine ⟨0, fun x => ?_⟩
      have hx := h x
      rw [iteratedDeriv_zero] at hx
      simp [hx]
  | succ k =>
      rcases exists_polynomial_of_iteratedDeriv_succ_eq_zero k hσ h with ⟨p, hp, _⟩
      exact ⟨p, hp⟩

/-! ## Step 3: difference quotients put `x^k · σ^(k)(w·x+θ)` in the closure -/

/-- **Step 3, key induction.** For smooth `σ`, every function
`x ↦ x^k * σ^(k)(w*x + θ)` lies in the uniform-on-compacta closure of `Σ₁(σ)`.

The inductive step differentiates in the weight `w`: the difference quotient
`(g_{w+h} - g_w)/h` lies in the closure (the closure is a subspace), and by the
mean value theorem it equals `x^(k+1) * σ^(k+1)(a + c·h·x)` for some `c ∈ (0,1)`
with `a = w*x+θ`; uniform continuity of `σ^(k+1)` on a compact set makes this
uniformly close to `x^(k+1) * σ^(k+1)(a)` for small `h`. -/
theorem closureUC_iteratedDeriv_monomial {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (k : ℕ) :
    ∀ (w θ : ℝ), closureUC (networkSpan1 σ)
      (fun x => x ^ k * iteratedDeriv k σ (w * x + θ)) := by
  induction k with
  | zero =>
      intro w θ
      have heq : (fun x : ℝ => x ^ 0 * iteratedDeriv 0 σ (w * x + θ)) = networkFun1 σ w θ := by
        ext x
        simp [networkFun1, iteratedDeriv_zero]
      rw [heq]
      exact closureUC.of_mem (networkFun1_mem_networkSpan1 σ w θ)
  | succ k ih =>
      intro w θ
      have hσk_diff : Differentiable ℝ (iteratedDeriv k σ) :=
        hσ.differentiable_iteratedDeriv k (coe_nat_lt_infty k)
      have hσk1_cont : Continuous (iteratedDeriv (k + 1) σ) :=
        hσ.continuous_iteratedDeriv (k + 1) (coe_nat_le_infty (k + 1))
      have hderiv : deriv (iteratedDeriv k σ) = iteratedDeriv (k + 1) σ :=
        (iteratedDeriv_succ (n := k) (f := σ)).symm
      refine closureUC.of_approx ?_
      intro K hK ε hε
      obtain ⟨C, hCpos, hC⟩ := IsCompact.exists_abs_le hK
      let K' : Set ℝ := (fun p : ℝ × ℝ => w * p.1 + θ + p.2) '' (K ×ˢ Set.Icc (-(C + 1)) (C + 1))
      have hK'_compact : IsCompact K' :=
        (hK.prod isCompact_Icc).image (by fun_prop)
      have h_mem_K' (x : ℝ) (hx : x ∈ K) (t : ℝ) (ht : |t| ≤ C + 1) : w * x + θ + t ∈ K' := by
        refine ⟨(x, t), ⟨hx, ?_⟩, rfl⟩
        exact abs_le.mp ht
      have h_unif : UniformContinuousOn (iteratedDeriv (k + 1) σ) K' :=
        hK'_compact.uniformContinuousOn_of_continuous hσk1_cont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at h_unif
      set ε' := ε / (C ^ (k + 1) + 1) with hε'
      have hε'_pos : 0 < ε' := div_pos hε (by positivity)
      rcases h_unif ε' hε'_pos with ⟨δ, hδ_pos, hδ⟩
      set h : ℝ := min (δ / (2 * C)) (1 / 2) with hh_def
      have hh_pos : 0 < h := by
        rw [hh_def]
        exact lt_min (div_pos hδ_pos (by linarith)) (by norm_num)
      have hh_ne : h ≠ 0 := by linarith
      have hh_le_one : |h| ≤ 1 := by
        have hle : h ≤ 1 / 2 := by rw [hh_def]; exact min_le_right _ _
        rw [abs_of_pos hh_pos]
        linarith
      let D : ℝ → ℝ := fun x =>
        (x ^ k * iteratedDeriv k σ ((w + h) * x + θ) - x ^ k * iteratedDeriv k σ (w * x + θ)) / h
      have hD_cl : closureUC (networkSpan1 σ) D := by
        have h₁ : closureUC (networkSpan1 σ)
            (fun x => x ^ k * iteratedDeriv k σ ((w + h) * x + θ)) := ih (w + h) θ
        have h₂ : closureUC (networkSpan1 σ)
            (fun x => x ^ k * iteratedDeriv k σ (w * x + θ)) := ih w θ
        have hsub : closureUC (networkSpan1 σ)
            ((fun x => x ^ k * iteratedDeriv k σ ((w + h) * x + θ)) -
             (fun x => x ^ k * iteratedDeriv k σ (w * x + θ))) :=
          closureUC.sub h₁ h₂
        have hsmul := closureUC.smul h⁻¹ hsub
        have heq : h⁻¹ • ((fun x => x ^ k * iteratedDeriv k σ ((w + h) * x + θ)) -
             (fun x => x ^ k * iteratedDeriv k σ (w * x + θ))) = D := by
          ext x
          simp [D, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
        rw [heq] at hsmul
        exact hsmul
      refine ⟨D, hD_cl, fun x hx => ?_⟩
      let a := w * x + θ
      -- mean value theorem applied to F(s) := σ^(k)(a + s*(h*x)) on [0,1]
      let F : ℝ → ℝ := fun s => iteratedDeriv k σ (a + s * (h * x))
      have hF_deriv (s : ℝ) : HasDerivAt F
          (iteratedDeriv (k + 1) σ (a + s * (h * x)) * (h * x)) s := by
        have hinner : HasDerivAt (fun s : ℝ => a + s * (h * x)) (h * x) s := by
          simpa [one_mul] using ((hasDerivAt_id s).mul_const (h * x)).const_add a
        have houter : HasDerivAt (iteratedDeriv k σ)
            (iteratedDeriv (k + 1) σ (a + s * (h * x))) (a + s * (h * x)) := by
          rw [← hderiv]
          exact (hσk_diff (a + s * (h * x))).hasDerivAt
        exact houter.comp s hinner
      have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
        (continuous_iff_continuousAt.mpr fun s => (hF_deriv s).continuousAt).continuousOn
      have hF_diff : DifferentiableOn ℝ F (Set.Ioo (0 : ℝ) 1) :=
        fun s _ => ((hF_deriv s).differentiableAt).differentiableWithinAt
      rcases exists_deriv_eq_slope F (by norm_num : (0 : ℝ) < 1) hF_cont hF_diff with
        ⟨c, hc_mem, hc_eq⟩
      have hderiv_F : deriv F c = iteratedDeriv (k + 1) σ (a + c * (h * x)) * (h * x) :=
        (hF_deriv c).deriv
      rw [hderiv_F] at hc_eq
      have hF1 : F 1 = iteratedDeriv k σ (a + h * x) := by simp [F]
      have hF0 : F 0 = iteratedDeriv k σ a := by simp [F]
      rw [hF1, hF0] at hc_eq
      simp only [sub_zero, div_one] at hc_eq
      -- hc_eq : σ^(k+1)(a + c*(h*x)) * (h*x) = σ^(k)(a + h*x) - σ^(k)(a)
      have hDx : D x = x ^ (k + 1) * iteratedDeriv (k + 1) σ (a + c * (h * x)) := by
        dsimp [D]
        have hnum : x ^ k * iteratedDeriv k σ ((w + h) * x + θ) -
            x ^ k * iteratedDeriv k σ (w * x + θ) =
            x ^ k * (iteratedDeriv (k + 1) σ (a + c * (h * x)) * (h * x)) := by
          rw [show (w + h) * x + θ = a + h * x by dsimp [a]; ring]
          rw [show w * x + θ = a by rfl]
          rw [← mul_sub]
          rw [← hc_eq]
        rw [hnum]
        field_simp [hh_ne]
        ring
      rw [hDx]
      rw [show w * x + θ = a by rfl, ← mul_sub, abs_mul]
      have hx_bound : |x| ≤ C := hC x hx
      have hpow : |x ^ (k + 1)| ≤ C ^ (k + 1) := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hx_bound (k + 1)
      have hc_abs : |c| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hc_mem.1, hc_mem.2]
      have hchx_bound : |c * (h * x)| ≤ C + 1 := by
        calc
          |c * (h * x)| = |c| * (|h| * |x|) := by rw [abs_mul, abs_mul]
          _ ≤ 1 * (1 * C) := by
            refine mul_le_mul hc_abs (mul_le_mul hh_le_one hx_bound (abs_nonneg _) (by norm_num))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
          _ = C := by ring
          _ ≤ C + 1 := by linarith
      have hpoint1 : a + c * (h * x) ∈ K' := by
        rw [show a + c * (h * x) = w * x + θ + (c * (h * x)) by dsimp [a]]
        exact h_mem_K' x hx (c * (h * x)) hchx_bound
      have hpoint2 : a ∈ K' := by
        rw [show a = w * x + θ + 0 by dsimp [a]; ring]
        exact h_mem_K' x hx 0 (by rw [abs_zero]; linarith)
      have hdist : dist (a + c * (h * x)) a < δ := by
        rw [Real.dist_eq, show a + c * (h * x) - a = c * (h * x) by ring]
        calc
          |c * (h * x)| = |c| * (|h| * |x|) := by rw [abs_mul, abs_mul]
          _ ≤ 1 * (|h| * C) := by
            refine mul_le_mul hc_abs
              (mul_le_mul (le_refl |h|) hx_bound (abs_nonneg _) (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
          _ = |h| * C := by ring
          _ = h * C := by rw [abs_of_pos hh_pos]
          _ ≤ (δ / (2 * C)) * C := by
            rw [hh_def]
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) hCpos.le
          _ = δ / 2 := by field_simp [ne_of_gt hCpos]
          _ < δ := by linarith
      have hσ_diff : |iteratedDeriv (k + 1) σ (a + c * (h * x)) - iteratedDeriv (k + 1) σ a| < ε' := by
        have h := hδ (a + c * (h * x)) hpoint1 a hpoint2 hdist
        rw [Real.dist_eq] at h
        exact h
      calc
        |x ^ (k + 1)| * |iteratedDeriv (k + 1) σ (a + c * (h * x)) - iteratedDeriv (k + 1) σ a|
            ≤ C ^ (k + 1) *
              |iteratedDeriv (k + 1) σ (a + c * (h * x)) - iteratedDeriv (k + 1) σ a| :=
          mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
        _ < C ^ (k + 1) * ε' :=
          mul_lt_mul_of_pos_left hσ_diff (by positivity : 0 < C ^ (k + 1))
        _ = C ^ (k + 1) * (ε / (C ^ (k + 1) + 1)) := by rw [hε']
        _ < ε := by
          rw [← mul_div_assoc]
          apply (div_lt_iff₀ (by positivity : 0 < C ^ (k + 1) + 1)).mpr
          nlinarith

/-! ## Step 3: monomials and polynomials lie in the closure -/

/-- Every monomial `x ↦ x^k` lies in the uniform-on-compacta closure of `Σ₁(σ)`
when `σ` is smooth and not a polynomial. -/
theorem closureUC_monomial {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσnp : ¬ IsPolynomial σ) (k : ℕ) :
    closureUC (networkSpan1 σ) (fun x : ℝ => x ^ k) := by
  rcases iteratedDeriv_ne_zero_of_not_isPolynomial hσ hσnp k with ⟨θ, hθ⟩
  have h := closureUC_iteratedDeriv_monomial hσ k 0 θ
  have heq : (fun x : ℝ => x ^ k * iteratedDeriv k σ (0 * x + θ)) =
      (iteratedDeriv k σ θ) • (fun x : ℝ => x ^ k) := by
    ext x
    simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [heq] at h
  have h' := closureUC.smul (iteratedDeriv k σ θ)⁻¹ h
  simpa [smul_smul, inv_mul_cancel₀ hθ] using h'

/-- Every polynomial function `x ↦ p.eval x` lies in the uniform-on-compacta
closure of `Σ₁(σ)` when `σ` is smooth and not a polynomial. -/
theorem closureUC_poly_eval {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσnp : ¬ IsPolynomial σ)
    (p : Polynomial ℝ) : closureUC (networkSpan1 σ) (fun x => p.eval x) := by
  have heq : (fun x => p.eval x) =
      (fun x => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i) := by
    ext x
    rw [Polynomial.eval_eq_sum_range]
  rw [heq]
  apply closureUC.finset_sum
  intro i _
  have hm : closureUC (networkSpan1 σ) (fun x : ℝ => x ^ i) := closureUC_monomial hσ hσnp i
  have hsmul := closureUC.smul (p.coeff i) hm
  have heq : (p.coeff i) • (fun x : ℝ => x ^ i) = (fun x => p.coeff i * x ^ i) := by
    ext x
    simp [Pi.smul_apply, smul_eq_mul]
  rw [heq] at hsmul
  exact hsmul

/-! ## Step 3: density in `C(ℝ)` -/

/-- **Step 3 of the proof of Theorem 1.** If `σ` is smooth (`C^∞`) and not a
polynomial, then `Σ₁(σ)` is uniformly dense on compacta in `C(ℝ)`.

The proof combines `closureUC_poly_eval` (all polynomials lie in the closure)
with the Weierstrass approximation theorem
(`exists_polynomial_near_of_continuousOn`). -/
theorem step3_smooth_dense {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσnp : ¬ IsPolynomial σ) :
    UniformDenseOnCompacta1 (networkSpan1 σ : Set (ℝ → ℝ)) continuousClass1 := by
  intro K hK g hg ε hε
  rcases hK.bddAbove with ⟨b, hb⟩
  rcases hK.bddBelow with ⟨a, ha⟩
  have hKsub : K ⊆ Set.Icc a b := fun x hx => ⟨ha hx, hb hx⟩
  rcases exists_polynomial_near_of_continuousOn a b g hg.continuousOn (ε / 2) (by linarith) with
    ⟨p, hp⟩
  rcases closureUC_poly_eval hσ hσnp p K hK (ε / 2) (by linarith) with ⟨f, hf_mem, hf_approx⟩
  refine ⟨f, hf_mem, fun x hx => ?_⟩
  have h1 := hf_approx x hx
  have h2 := hp x (hKsub hx)
  calc
    |f x - g x| = |(f x - p.eval x) + (p.eval x - g x)| := by congr 1; ring
    _ ≤ |f x - p.eval x| + |p.eval x - g x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

end LeshnoNonpolynomial
