module

public import HornikApproximation.Approximation

/-!
# Gallant & White (1988): the cosine squasher

This file constructs the "cosine squasher" function from

* Gallant, S. I., & White, H. (1988). Learning in artificial neural networks:
  A statistical perspective. In *Proceedings of the IEEE International Conference
  on Neural Networks* (pp. I-355–I-360).

The cosine squasher is the key building block for Lemma A.3 of Hornik,
Stinchcombe & White (1989), which shows that any squashing function can
approximate `cos` on any compact interval.

## Definition

The cosine squasher `Ψ : ℝ → ℝ` is defined piecewise:

* `Ψ(x) = 0` for `x ≤ -π/2`
* `Ψ(x) = (1 + sin x) / 2` for `-π/2 ≤ x ≤ π/2`
* `Ψ(x) = 1` for `x ≥ π/2`

It rises continuously from 0 to 1 as `x` goes from `-π/2` to `π/2`, passing
through `1/2` at `x = 0`.

## Main results

* `cosineSquasher_isSquashing` — `Ψ` is a squashing function (Definition 2.3):
  monotone, maps into `[0,1]`, tends to 0 at `-∞` and 1 at `+∞`.
* `continuous_cosineSquasher` — `Ψ` is continuous on `ℝ`.
* `cosineSquasher_sub_cosineSquasher_neg_eq_sin` — on `[-π/2, π/2]`,
  `Ψ(x) - Ψ(-x) = sin x`.
* `cos_eq_on_Icc_neg_pi_pi` — on `[-π, π]`,
  `cos x = 2·Ψ(x + π/2) - 2·Ψ(x - π/2) - 1`.
* `cos_scaling_on_Icc` — for any `M > 0`, scaling the argument gives an
explicit finite linear combination of shifted copies of `Ψ` that equals
`cos(π·x/(2M))` on `[-M, M]`.
* `lemma_A_3` — every squashing function uniformly approximates `cos` on
arbitrary intervals `[-M, M]`, using finite tilings by cosine bumps.
-/

@[expose] public section

namespace HornikApproximation

open Filter Set Metric
open scoped Topology Real

/-! ## Definition of the cosine squasher -/

/-- The **cosine squasher** function from Gallant & White (1988).

* `Ψ(x) = 0` for `x ≤ -π/2`
* `Ψ(x) = (1 + sin x) / 2` for `-π/2 ≤ x ≤ π/2`
* `Ψ(x) = 1` for `x ≥ π/2`

This is a continuous squashing function that rises from 0 to 1 on `[-π/2, π/2]`.
-/
noncomputable def cosineSquasher (x : ℝ) : ℝ :=
  if x ≤ -(π / 2) then 0
  else if x ≤ π / 2 then (1 + Real.sin x) / 2
  else 1

/-! ## Piecewise formulas -/

@[simp] theorem cosineSquasher_of_le_neg_pi_div_two {x : ℝ} (h : x ≤ -(π / 2)) :
    cosineSquasher x = 0 := by
  unfold cosineSquasher; simp [h]

theorem cosineSquasher_of_ge_pi_div_two {x : ℝ} (h : π / 2 ≤ x) :
    cosineSquasher x = 1 := by
  unfold cosineSquasher
  have hnot : ¬ x ≤ -(π / 2) := by linarith [Real.pi_pos]
  by_cases hle : x ≤ π / 2
  · -- x = π/2 (since h gives π/2 ≤ x)
    have h_eq : x = π / 2 := by linarith
    subst h_eq
    have hnot' : ¬ (π / 2 : ℝ) ≤ -(π / 2) := by linarith [Real.pi_pos]
    have hle' : (π / 2 : ℝ) ≤ π / 2 := le_refl _
    rw [ite_eq_right hnot', ite_eq_left hle']
    simp [Real.sin_pi_div_two]
  · -- x > π/2
    rw [ite_eq_right hnot, ite_eq_right hle]

theorem cosineSquasher_of_mem_Icc {x : ℝ} (h : x ∈ Set.Icc (-(π / 2)) (π / 2)) :
    cosineSquasher x = (1 + Real.sin x) / 2 := by
  rcases h with ⟨hleft, hright⟩
  unfold cosineSquasher
  by_cases hle : x ≤ -(π / 2)
  · -- Then x = -(π/2) (since hleft gives -(π/2) ≤ x)
    have h_eq : x = -(π / 2) := by linarith
    subst h_eq
    simp [Real.sin_neg, Real.sin_pi_div_two]
  · -- x > -(π/2), so the first condition is false
    simp [hle, hright]

/-! ## Values at key points -/

@[simp] theorem cosineSquasher_neg_pi_div_two : cosineSquasher (-(π / 2)) = 0 :=
  cosineSquasher_of_le_neg_pi_div_two (le_refl _)

@[simp] theorem cosineSquasher_pi_div_two : cosineSquasher (π / 2) = 1 := by
  unfold cosineSquasher
  have hnot : ¬ (π / 2 : ℝ) ≤ -(π / 2) := by linarith [Real.pi_pos]
  have hle : (π / 2 : ℝ) ≤ π / 2 := le_refl _
  rw [ite_eq_right hnot, ite_eq_left hle]
  simp [Real.sin_pi_div_two]

@[simp] theorem cosineSquasher_zero : cosineSquasher 0 = 1 / 2 := by
  unfold cosineSquasher
  have hnot_left : ¬ (0 : ℝ) ≤ -(π / 2) := by linarith [Real.pi_pos]
  have hle_right : (0 : ℝ) ≤ π / 2 := by linarith [Real.pi_pos]
  simp [hnot_left, hle_right, Real.sin_zero]

/-! ## Boundedness in `[0,1]` -/

theorem cosineSquasher_mem_Icc (x : ℝ) : cosineSquasher x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cosineSquasher
  split
  · -- x ≤ -(π/2): value is 0
    exact ⟨by norm_num, by norm_num⟩
  · split
    · -- -(π/2) < x ≤ π/2: value is (1 + sin x)/2
      have hlow : -1 ≤ Real.sin x := Real.neg_one_le_sin _
      have hhigh : Real.sin x ≤ 1 := Real.sin_le_one _
      constructor <;> nlinarith
    · -- x > π/2: value is 1
      exact ⟨by norm_num, by norm_num⟩

theorem cosineSquasher_zero_le (x : ℝ) : 0 ≤ cosineSquasher x :=
  (cosineSquasher_mem_Icc x).1

theorem cosineSquasher_le_one (x : ℝ) : cosineSquasher x ≤ 1 :=
  (cosineSquasher_mem_Icc x).2

/-! ## Monotonicity -/

theorem cosineSquasher_monotone : Monotone cosineSquasher := by
  intro a b hle
  by_cases hb_left : b ≤ -(π / 2)
  · -- b ≤ -π/2, so a ≤ b ≤ -π/2, both map to 0
    have ha_left : a ≤ -(π / 2) := by linarith
    simp [cosineSquasher_of_le_neg_pi_div_two ha_left,
      cosineSquasher_of_le_neg_pi_div_two hb_left]
  · -- b > -π/2
    by_cases ha_left : a ≤ -(π / 2)
    · -- a ≤ -π/2 < b: cosineSquasher a = 0 ≤ cosineSquasher b
      rw [cosineSquasher_of_le_neg_pi_div_two ha_left]
      exact cosineSquasher_zero_le b
    · -- a > -π/2
      by_cases ha_right : π / 2 < a
      · -- a > π/2, so b ≥ a > π/2, both map to 1
        have hb_right : π / 2 < b := by linarith
        rw [cosineSquasher_of_ge_pi_div_two (by linarith),
          cosineSquasher_of_ge_pi_div_two (by linarith)]
      · -- a ≤ π/2 (and a > -π/2)
        have ha_mid_right : a ≤ π / 2 := by linarith
        by_cases hb_right : π / 2 < b
        · -- a ∈ (-π/2, π/2], b > π/2: cosineSquasher a ≤ 1 = cosineSquasher b
          have hb_ge : π / 2 ≤ b := by linarith
          rw [cosineSquasher_of_ge_pi_div_two hb_ge]
          exact cosineSquasher_le_one a
        · -- both a, b ∈ (-π/2, π/2]
          have hb_mid_right : b ≤ π / 2 := by linarith
          have ha_mem : a ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, ha_mid_right⟩
          have hb_mem : b ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, hb_mid_right⟩
          have hsin_mono : MonotoneOn Real.sin (Set.Icc (-(π / 2)) (π / 2)) :=
            Real.strictMonoOn_sin.monotoneOn
          have hsin_le : Real.sin a ≤ Real.sin b :=
            hsin_mono ha_mem hb_mem hle
          rw [cosineSquasher_of_mem_Icc ha_mem, cosineSquasher_of_mem_Icc hb_mem]
          nlinarith

/-! ## Limits at `±∞` -/

theorem cosineSquasher_tendsto_atTop : Tendsto cosineSquasher atTop (𝓝 1) := by
  have heq : cosineSquasher =ᶠ[atTop] fun _ => (1 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (π / 2)] with x hx
    exact cosineSquasher_of_ge_pi_div_two hx
  exact heq.tendsto

theorem cosineSquasher_tendsto_atBot : Tendsto cosineSquasher atBot (𝓝 0) := by
  have heq : cosineSquasher =ᶠ[atBot] fun _ => (0 : ℝ) := by
    filter_upwards [Filter.eventually_le_atBot (-(π / 2))] with x hx
    exact cosineSquasher_of_le_neg_pi_div_two hx
  exact heq.tendsto

/-! ## The cosine squasher is a squashing function -/

/-- The cosine squasher is a squashing function (Hornik Definition 2.3):
monotone, maps into `[0,1]`, tends to 0 at `-∞` and 1 at `+∞`. -/
theorem cosineSquasher_isSquashing : IsSquashing cosineSquasher := by
  refine ⟨cosineSquasher_mem_Icc, cosineSquasher_monotone,
    cosineSquasher_tendsto_atTop, cosineSquasher_tendsto_atBot⟩

/-! ## Continuity -/

/-- The cosine squasher is continuous on `ℝ`.  The proof uses `Continuous.if_le`
for each of the two nested conditionals, with the boundary conditions verified
by evaluating `sin` at `±π/2`. -/
theorem continuous_cosineSquasher : Continuous cosineSquasher := by
  unfold cosineSquasher
  -- Inner conditional: if x ≤ π/2 then (1+sin x)/2 else 1
  have h_inner : Continuous (fun x : ℝ => if x ≤ π / 2 then (1 + Real.sin x) / 2 else 1) := by
    refine Continuous.if_le ?_ ?_ ?_ ?_ ?_
    · -- f' = (1+sin x)/2 is continuous
      continuity
    · -- g' = 1 is continuous
      continuity
    · -- f x = x is continuous
      continuity
    · -- g x = π/2 is continuous
      continuity
    · -- boundary: when x = π/2, (1+sin(π/2))/2 = 1
      intro x h_eq
      have hx : x = π / 2 := h_eq
      subst hx
      simp [Real.sin_pi_div_two]
  -- Outer conditional: if x ≤ -(π/2) then 0 else (inner)
  refine Continuous.if_le ?_ ?_ ?_ ?_ ?_
  · -- f' = 0 is continuous
    continuity
  · -- g' = inner is continuous
    exact h_inner
  · -- f x = x is continuous
    continuity
  · -- g x = -(π/2) is continuous
    continuity
  · -- boundary: when x = -(π/2), 0 = inner(x)
    intro x h_eq
    have hx : x = -(π / 2) := h_eq
    subst hx
    -- inner(-(π/2)): we need to evaluate the inner if at -(π/2).
    -- Since -(π/2) ≤ π/2 (because π > 0), the inner if takes the first branch.
    have hle : (-(π / 2) : ℝ) ≤ π / 2 := by linarith [Real.pi_pos]
    simp [hle, Real.sin_neg, Real.sin_pi_div_two]

/-! ## Relation to `sin` and `cos` on `[-π/2, π/2]` -/

/-- On `[-π/2, π/2]`, the cosine squasher equals `(1 + sin x) / 2`. -/
theorem cosineSquasher_eq_on_Icc {x : ℝ} (h : x ∈ Set.Icc (-(π / 2)) (π / 2)) :
    cosineSquasher x = (1 + Real.sin x) / 2 :=
  cosineSquasher_of_mem_Icc h

/-- On `[-π/2, π/2]`, `Ψ(x) - Ψ(-x) = sin x`.
This is the key identity relating the cosine squasher to the sine function. -/
theorem cosineSquasher_sub_cosineSquasher_neg_eq_sin {x : ℝ}
    (h : x ∈ Set.Icc (-(π / 2)) (π / 2)) :
    cosineSquasher x - cosineSquasher (-x) = Real.sin x := by
  have hneg : -x ∈ Set.Icc (-(π / 2)) (π / 2) := by
    rcases h with ⟨hleft, hright⟩
    constructor <;> linarith
  rw [cosineSquasher_eq_on_Icc h, cosineSquasher_eq_on_Icc hneg]
  rw [Real.sin_neg]
  ring

/-! ## Recovering `cos` on `[-π, π]` -/

/-- On `[-π, π]`, the cosine function can be expressed as a finite linear
combination of shifted copies of the cosine squasher:

`cos x = 2·Ψ(x + π/2) - 2·Ψ(x - π/2) - 1`

This identity is the core of Lemma A.3: it shows that `cos` on `[-π, π]`
belongs to the `Σ` class generated by `Ψ` (with the constant `-1` expressed as
`-2·Ψ(0)` since `Ψ(0) = 1/2`). -/
theorem cos_eq_on_Icc_neg_pi_pi {x : ℝ} (h : x ∈ Set.Icc (-π) π) :
    Real.cos x = 2 * cosineSquasher (x + π / 2) - 2 * cosineSquasher (x - π / 2) - 1 := by
  rcases h with ⟨hleft, hright⟩
  by_cases hpos : 0 ≤ x
  · -- x ∈ [0, π]
    have h_add : π / 2 ≤ x + π / 2 := by linarith
    have h_sub_mem : x - π / 2 ∈ Set.Icc (-(π / 2)) (π / 2) := by
      constructor <;> linarith
    rw [cosineSquasher_of_ge_pi_div_two h_add]
    rw [cosineSquasher_eq_on_Icc h_sub_mem]
    rw [Real.sin_sub_pi_div_two]
    ring
  · -- x ∈ [-π, 0)
    have h_neg : x ≤ 0 := by linarith
    have h_add_mem : x + π / 2 ∈ Set.Icc (-(π / 2)) (π / 2) := by
      constructor <;> linarith
    have h_sub : x - π / 2 ≤ -(π / 2) := by linarith
    rw [cosineSquasher_eq_on_Icc h_add_mem]
    rw [cosineSquasher_of_le_neg_pi_div_two h_sub]
    rw [Real.sin_add_pi_div_two]
    ring

/-! ## Scaling to arbitrary intervals `[-M, M]` -/

/-- For any `M > 0`, define the scaled function

`f_M(x) = 2·Ψ(π·x/(2M) + π/2) - 2·Ψ(π·x/(2M) - π/2) - 2·Ψ(0)`

Then `f_M(x) = cos(π·x/(2M))` for all `x ∈ [-M, M]`.

The function `f_M` is an explicit finite linear combination of shifted/scaled
copies of `Ψ` (with coefficients `2, -2, -2` and affine arguments
`π·x/(2M) + π/2`, `π·x/(2M) - π/2`, `0`), hence belongs to the one-dimensional
`Σ` class `Σ'(Ψ)`.  The constant term `-1` is expressed as `-2·Ψ(0)` since
`Ψ(0) = 1/2`.

By composing with the affine map `x ↦ 2M·x/π`, one recovers `cos x` on
`[-π/2, π/2]`.  For larger intervals, `exists_sum_cosineBump` below formalizes
a finite tiling using the `2π`-periodicity of `cos`; `lemma_A_3` then applies
the general network approximation theorem. -/
theorem cos_scaling_on_Icc (M : ℝ) (hM : M > 0) (x : ℝ) (hx : x ∈ Set.Icc (-M) M) :
    Real.cos (π * x / (2 * M)) =
      2 * cosineSquasher (π * x / (2 * M) + π / 2)
      - 2 * cosineSquasher (π * x / (2 * M) - π / 2)
      - 2 * cosineSquasher 0 := by
  rw [cosineSquasher_zero]
  -- Goal: cos(π·x/(2M)) = 2·Ψ(π·x/(2M) + π/2) - 2·Ψ(π·x/(2M) - π/2) - 1
  set t := π * x / (2 * M) with ht
  have ht_mem : t ∈ Set.Icc (-π) π := by
    rcases hx with ⟨hx_left, hx_right⟩
    have hπ : 0 < π := Real.pi_pos
    have hM2 : 0 < 2 * M := by linarith
    constructor
    · -- -π ≤ t = π·x/(2M)
      dsimp [t]
      field_simp [hM2.ne.symm]
      nlinarith [Real.pi_pos]
    · -- t = π·x/(2M) ≤ π
      dsimp [t]
      field_simp [hM2.ne.symm]
      nlinarith [Real.pi_pos]
  -- Now use the identity on [-π, π]
  have hcos := cos_eq_on_Icc_neg_pi_pi ht_mem
  -- hcos : cos t = 2·Ψ(t + π/2) - 2·Ψ(t - π/2) - 1
  dsimp [t] at hcos ⊢
  -- Now hcos gives exactly the goal (after moving the -1 to the other side)
  linarith [hcos]

/-! ## From approximation of an activation to approximation of its networks

Lemma A.2 approximates one continuous squashing activation by networks using an
arbitrary squashing activation.  The following closure and error-bound lemmas
extend that approximation termwise to every finite one-dimensional `Σ` network.
-/

theorem sigmaClassℝ_add_lambda {Ψ : ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : f ∈ sigmaClassℝ Ψ) (hg : g ∈ sigmaClassℝ Ψ) :
    (fun x => f x + g x) ∈ sigmaClassℝ Ψ := by
  rcases hf with ⟨N, β, a, b, rfl⟩
  rcases hg with ⟨M, γ, c, d, rfl⟩
  refine ⟨N + M, Fin.addCases β γ, Fin.addCases a c, Fin.addCases b d, ?_⟩
  ext x
  simp [sigmaNetworkℝ, Fin.sum_univ_add, Fin.addCases]

theorem sigmaClassℝ_comp_affineMapℝ {Ψ : ℝ → ℝ} {h : ℝ → ℝ}
    (hh : h ∈ sigmaClassℝ Ψ) (c d : ℝ) :
    (fun x => h (c * x + d)) ∈ sigmaClassℝ Ψ := by
  rcases hh with ⟨N, β, a, b, rfl⟩
  refine ⟨N, β, fun j => a j * c, fun j => a j * d + b j, ?_⟩
  ext x
  simp only [sigmaNetworkℝ_apply]
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  ring

theorem sigmaClassℝ_sum {Ψ : ℝ → ℝ} {ι : Type*} [Fintype ι]
    (β : ι → ℝ) (g : ι → ℝ → ℝ) (hg : ∀ j, g j ∈ sigmaClassℝ Ψ) :
    (fun x => ∑ j, β j * g j x) ∈ sigmaClassℝ Ψ := by
  classical
  have h : ∀ s : Finset ι, (fun x => ∑ j ∈ s, β j * g j x) ∈ sigmaClassℝ Ψ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
        ext x
        simp [sigmaNetworkℝ]
    | @insert i s hi ih =>
        have hterm : (fun x => β i * g i x) ∈ sigmaClassℝ Ψ := by
          exact sigmaClassℝ_smul (Ψ := Ψ) (β i) (hg i)
        have hadd := sigmaClassℝ_add_lambda hterm ih
        simpa [hi] using hadd
  simpa using h Finset.univ

theorem sigmaClassℝ_approx {F Ψ : ℝ → ℝ}
    (hF : IsSquashing F) (hFcont : Continuous F) (hΨ : IsSquashing Ψ)
    {h : ℝ → ℝ} (hh : h ∈ sigmaClassℝ F) {ε : ℝ} (hε : ε > 0) :
    ∃ g ∈ sigmaClassℝ Ψ, ∀ x, |g x - h x| < ε := by
  rcases hh with ⟨N, β, a, b, rfl⟩
  let C : ℝ := ∑ j, |β j|
  have hC : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg fun j _ => abs_nonneg (β j)
  let δ : ℝ := ε / (C + 1)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos hε (by linarith)
  have h_each : ∀ j : Fin N, ∃ H ∈ sigmaClassℝ Ψ, ∀ y, |F y - H y| < δ := by
    intro j
    rcases lemma_A_2 hF hFcont hΨ hδ with ⟨H, hHmem, hH, _⟩
    exact ⟨H, hHmem, hH⟩
  choose H hHmem hH using h_each
  let g : ℝ → ℝ := fun x => ∑ j, β j * H j (a j * x + b j)
  have hgmem : g ∈ sigmaClassℝ Ψ := by
    apply sigmaClassℝ_sum β (fun j x => H j (a j * x + b j))
    intro j
    exact sigmaClassℝ_comp_affineMapℝ (hHmem j) (a j) (b j)
  refine ⟨g, hgmem, ?_⟩
  intro x
  have hterm (j : Fin N) :
      |β j * H j (a j * x + b j) - β j * F (a j * x + b j)| ≤ |β j| * δ := by
    rw [← mul_sub, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg (β j))
    rw [abs_sub_comm]
    exact (hH j (a j * x + b j)).le
  have hdiff : g x - sigmaNetworkℝ F β a b x =
      ∑ j, (β j * H j (a j * x + b j) - β j * F (a j * x + b j)) := by
    dsimp [g]
    rw [Finset.sum_sub_distrib]
  have htriangle : |g x - sigmaNetworkℝ F β a b x| ≤ C * δ := by
    calc
      |g x - sigmaNetworkℝ F β a b x| =
          |∑ j, (β j * H j (a j * x + b j) - β j * F (a j * x + b j))| := by rw [hdiff]
      _ ≤ ∑ j, |β j * H j (a j * x + b j) - β j * F (a j * x + b j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |β j| * δ := Finset.sum_le_sum fun j _ => hterm j
      _ = C * δ := by rw [Finset.sum_mul]
  have hCδ : C * δ < ε := by
    dsimp [δ]
    rw [show C * (ε / (C + 1)) = (C * ε) / (C + 1) by ring]
    apply (div_lt_iff₀ (by linarith : 0 < C + 1)).mpr
    nlinarith
  exact lt_of_le_of_lt htriangle hCδ

/-! ## Exact cosine networks on arbitrary bounded intervals

The bump `cosineBump x = 2F(x+π/2) - 2F(x-π/2)` equals `1 + cos x` on
`[-π, π]` and vanishes outside.  Its `2π`-shifted copies therefore tile the
real line.  On any bounded interval, finitely many copies sum to `1 + cos x`;
subtracting the constant network `1 = 2F(0)` gives an exact cosine network.
-/

noncomputable def cosineBump (x : ℝ) : ℝ :=
  2 * cosineSquasher (x + π / 2) - 2 * cosineSquasher (x - π / 2)

theorem cosineBump_eq_on_Icc {x : ℝ} (hx : x ∈ Set.Icc (-π) π) :
    cosineBump x = 1 + Real.cos x := by
  have h := cos_eq_on_Icc_neg_pi_pi hx
  dsimp [cosineBump]
  linarith

theorem cosineBump_eq_zero_of_le_neg_pi {x : ℝ} (hx : x ≤ -π) :
    cosineBump x = 0 := by
  have h₁ : x + π / 2 ≤ -(π / 2) := by linarith
  have h₂ : x - π / 2 ≤ -(π / 2) := by linarith [Real.pi_pos]
  simp [cosineBump, cosineSquasher_of_le_neg_pi_div_two h₁,
    cosineSquasher_of_le_neg_pi_div_two h₂]

theorem cosineBump_eq_zero_of_ge_pi {x : ℝ} (hx : π ≤ x) :
    cosineBump x = 0 := by
  have h₁ : π / 2 ≤ x + π / 2 := by linarith [Real.pi_pos]
  have h₂ : π / 2 ≤ x - π / 2 := by linarith
  simp [cosineBump, cosineSquasher_of_ge_pi_div_two h₁,
    cosineSquasher_of_ge_pi_div_two h₂]

theorem exists_sum_cosineBump (M : ℝ) (_hM : M > 0) :
    ∃ K : ℕ, ∀ x ∈ Set.Icc (-M) M,
      (∑ j : Fin (2 * K + 1),
        cosineBump (x - 2 * π * ((j.val : ℝ) - (K : ℝ)))) = 1 + Real.cos x := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((M + π) / (2 * π))
  refine ⟨K, ?_⟩
  intro x hx
  have hπ : 0 < π := Real.pi_pos
  have h2π : 0 < 2 * π := by positivity
  let n : ℤ := ⌊x / (2 * π) + 1 / 2⌋
  have hn_le : (n : ℝ) ≤ x / (2 * π) + 1 / 2 := by
    exact Int.floor_le _
  have hn_lt : x / (2 * π) + 1 / 2 < (n : ℝ) + 1 := by
    exact Int.lt_floor_add_one _
  have hn_lower' : ((n : ℝ) - 1 / 2) * (2 * π) ≤ x := by
    apply (le_div_iff₀ h2π).mp
    linarith
  have hn_upper' : x < ((n : ℝ) + 1 / 2) * (2 * π) := by
    apply (div_lt_iff₀ h2π).mp
    linarith
  have hy_lower : -π ≤ x - 2 * π * (n : ℝ) := by
    nlinarith
  have hy_upper : x - 2 * π * (n : ℝ) ≤ π := by
    nlinarith
  have hn_upper_real : (n : ℝ) < (K : ℝ) := by
    have hprod : 2 * π * (n : ℝ) ≤ M + π := by
      rcases hx with ⟨hxleft, hxright⟩
      nlinarith
    have hdiv : (n : ℝ) ≤ (M + π) / (2 * π) := by
      apply (le_div_iff₀ h2π).mpr
      nlinarith
    linarith
  have hn_lower_real : -(K : ℝ) < (n : ℝ) := by
    have hprod : -(M + π) ≤ 2 * π * (n : ℝ) := by
      rcases hx with ⟨hxleft, hxright⟩
      nlinarith
    have hdiv : -((M + π) / (2 * π)) ≤ (n : ℝ) := by
      rw [← neg_div]
      apply (div_le_iff₀ h2π).mpr
      nlinarith
    linarith
  have hn_lower : -(K : ℤ) ≤ n := by
    exact_mod_cast (show -(K : ℝ) ≤ (n : ℝ) by linarith)
  have hn_upper : n ≤ (K : ℤ) := by
    exact_mod_cast (show (n : ℝ) ≤ (K : ℝ) by linarith)
  let j : Fin (2 * K + 1) := ⟨(n + (K : ℤ)).toNat, by omega⟩
  have hj_shift : (j.val : ℝ) - (K : ℝ) = (n : ℝ) := by
    have hnK : 0 ≤ n + (K : ℤ) := by omega
    have hval : (j.val : ℤ) = n + (K : ℤ) := by
      exact Int.toNat_of_nonneg hnK
    exact_mod_cast (show (j.val : ℤ) - (K : ℤ) = n by omega)
  have hsum : (∑ k : Fin (2 * K + 1),
      cosineBump (x - 2 * π * ((k.val : ℝ) - (K : ℝ)))) =
      cosineBump (x - 2 * π * ((j.val : ℝ) - (K : ℝ))) := by
    apply Finset.sum_eq_single j
    · intro k _ hkj
      have hkv : k.val ≠ j.val := by
        intro h
        apply hkj
        ext
        exact h
      rcases Nat.lt_or_ge k.val j.val with hlt | hge
      · have hreal : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by
          exact_mod_cast (show k.val + 1 ≤ j.val by omega)
        have hshift : ((k.val : ℝ) - (K : ℝ)) + 1 ≤ (j.val : ℝ) - (K : ℝ) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left hshift (show 0 ≤ 2 * π by positivity)
        apply cosineBump_eq_zero_of_ge_pi
        nlinarith
      · have hgt : j.val < k.val := by omega
        have hreal : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by
          exact_mod_cast (show j.val + 1 ≤ k.val by omega)
        have hshift : ((j.val : ℝ) - (K : ℝ)) + 1 ≤ (k.val : ℝ) - (K : ℝ) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left hshift (show 0 ≤ 2 * π by positivity)
        apply cosineBump_eq_zero_of_le_neg_pi
        nlinarith
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [hsum, hj_shift]
  have hb := cosineBump_eq_on_Icc (show x - 2 * π * (n : ℝ) ∈ Set.Icc (-π) π from
    ⟨hy_lower, hy_upper⟩)
  rw [hb]
  have hcos : Real.cos (x - 2 * π * (n : ℝ)) = Real.cos x := by
    rw [show x - 2 * π * (n : ℝ) = x - (n : ℝ) * (2 * π) by ring]
    exact Real.cos_sub_int_mul_two_pi x n
  rw [hcos]


theorem cosineBump_mem_sigmaClassℝ :
    cosineBump ∈ sigmaClassℝ cosineSquasher := by
  refine ⟨2, ![2, -2], ![1, 1], ![π / 2, -(π / 2)], ?_⟩
  ext x
  simp [cosineBump, sigmaNetworkℝ, Fin.sum_univ_two]
  ring_nf

noncomputable def cosineTilingNetwork (K : ℕ) : ℝ → ℝ :=
  fun x => (∑ j : Fin (2 * K + 1),
    cosineBump (x - 2 * π * ((j.val : ℝ) - (K : ℝ)))) - 1

theorem cosineTilingNetwork_mem_sigmaClassℝ (K : ℕ) :
    cosineTilingNetwork K ∈ sigmaClassℝ cosineSquasher := by
  have hterm : ∀ j : Fin (2 * K + 1),
      (fun x => cosineBump (x - 2 * π * ((j.val : ℝ) - (K : ℝ)))) ∈
        sigmaClassℝ cosineSquasher := by
    intro j
    have h := sigmaClassℝ_comp_affineMapℝ cosineBump_mem_sigmaClassℝ 1
      (-(2 * π * ((j.val : ℝ) - (K : ℝ))))
    simpa only [one_mul, sub_eq_add_neg] using h
  have hsum : (fun x => ∑ j : Fin (2 * K + 1),
      cosineBump (x - 2 * π * ((j.val : ℝ) - (K : ℝ)))) ∈
      sigmaClassℝ cosineSquasher := by
    have h := sigmaClassℝ_sum (fun _ : Fin (2 * K + 1) => (1 : ℝ))
      (fun j x => cosineBump (x - 2 * π * ((j.val : ℝ) - (K : ℝ)))) hterm
    simpa using h
  have hconst : (fun _ : ℝ => (-1 : ℝ)) ∈ sigmaClassℝ cosineSquasher := by
    refine ⟨1, fun _ => -2, fun _ => 0, fun _ => 0, ?_⟩
    ext x
    simp [sigmaNetworkℝ, cosineSquasher_zero]
  have hadd := sigmaClassℝ_add_lambda hsum hconst
  unfold cosineTilingNetwork
  simpa only [sub_eq_add_neg] using hadd

/-- **Lemma A.3** (Hornik, Stinchcombe & White 1989).
For every squashing function `Ψ`, every `ε > 0`, and every `M > 0`, some
one-dimensional `Σ'(Ψ)` network approximates `cos` uniformly on `[-M, M]`. -/
theorem lemma_A_3 {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ)
    {ε M : ℝ} (hε : ε > 0) (hM : M > 0) :
    ∃ f ∈ sigmaClassℝ Ψ, ∀ x ∈ Set.Icc (-M) M, |f x - Real.cos x| < ε := by
  obtain ⟨K, hK⟩ := exists_sum_cosineBump M hM
  let h := cosineTilingNetwork K
  have hh : h ∈ sigmaClassℝ cosineSquasher := cosineTilingNetwork_mem_sigmaClassℝ K
  obtain ⟨f, hfmem, hf⟩ := sigmaClassℝ_approx cosineSquasher_isSquashing
    continuous_cosineSquasher hΨ hh hε
  refine ⟨f, hfmem, ?_⟩
  intro x hx
  have hxeq : h x = Real.cos x := by
    have hsum := hK x hx
    dsimp [h, cosineTilingNetwork]
    rw [hsum]
    ring
  rw [← hxeq]
  exact hf x

/-! ## Lemma A.4: trigonometric polynomial approximation -/

/-- **Lemma A.4** (Hornik, Stinchcombe & White 1989).

Let `g(x) = Σ_{i=1}^Q β_i · cos(A_i(x))` where each `A_i` is an affine map on `ℝ^r`.
For any squashing function `Ψ`, any compact `K ⊆ ℝ^r`, and any `ε > 0`,
there exists `f ∈ Σ'(Ψ)` such that `sup_{x∈K} |g(x) - f(x)| < ε`. -/
theorem lemma_A_4 {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {Q : ℕ}
    (β : Fin Q → ℝ) (w : Fin Q → Fin r → ℝ) (b : Fin Q → ℝ)
    {K : Set (Fin r → ℝ)} (hK : IsCompact K) {ε : ℝ} (hε : ε > 0) :
    ∃ f ∈ sigmaClass Ψ r, ∀ x ∈ K,
      |f x - (∑ i, β i * Real.cos (affineMap (w i) (b i) x))| < ε := by
  -- Step 1: Find M > 0 bounding all |A_i(x)| for x ∈ K
  obtain ⟨M, hM_pos, hM_bound⟩ := exists_bound_affineMaps_on_compact w b K hK
  -- Step 2: Compute the error budget: δ = ε / (Σ|β_i| + 1)
  set S := ∑ i : Fin Q, |β i| with hS_def
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  set δ := ε / (S + 1) with hδ_def
  have hδ_pos : δ > 0 := div_pos hε (by linarith)
  -- Step 3: For each i, get h_i ∈ Σ'(Ψ) (1D) approximating cos on [-M, M] within δ
  have h_each : ∀ i : Fin Q, ∃ h_i ∈ sigmaClassℝ Ψ,
      ∀ t ∈ Set.Icc (-M) M, |h_i t - Real.cos t| < δ := by
    intro i
    exact lemma_A_3 hΨ hδ_pos hM_pos
  choose h h_mem h_approx using h_each
  -- Step 4: Compose each h_i with its affine map A_i to get r-D Σ networks
  have h_composed_mem : ∀ i : Fin Q, (h i ∘ affineMap (w i) (b i)) ∈ sigmaClass Ψ r := by
    intro i
    exact sigmaClassℝ_comp_affine (h_mem i) (w i) (b i)
  -- Step 5: Build f = Σ_i β_i · (h_i ∘ A_i) and show it's in Σ'(Ψ)
  set f := fun x => ∑ i : Fin Q, β i * (h i (affineMap (w i) (b i) x)) with hf_def
  have hf_mem : f ∈ sigmaClass Ψ r := by
    rw [hf_def]
    have h_eq : (fun x => ∑ i : Fin Q, β i * (h i (affineMap (w i) (b i) x))) =
        (fun x => ∑ i : Fin Q, β i * ((h i ∘ affineMap (w i) (b i)) x)) := by
      ext x; simp
    rw [h_eq]
    exact sigmaClass_sum β (fun i => h i ∘ affineMap (w i) (b i)) h_composed_mem
  refine ⟨f, hf_mem, ?_⟩
  -- Step 6: Error bound on K
  intro x hx
  have h_term_bound (i : Fin Q) :
      |h i (affineMap (w i) (b i) x) - Real.cos (affineMap (w i) (b i) x)| < δ := by
    apply h_approx i (affineMap (w i) (b i) x)
    rw [Set.mem_Icc]
    have h_bound := hM_bound i x hx
    rw [abs_le] at h_bound
    exact h_bound
  have h_sum_le : |f x - (∑ i, β i * Real.cos (affineMap (w i) (b i) x))| ≤ S * δ := by
    rw [hf_def]
    calc
      |(∑ i : Fin Q, β i * h i (affineMap (w i) (b i) x)) -
          (∑ i : Fin Q, β i * Real.cos (affineMap (w i) (b i) x))|
          = |∑ i : Fin Q, (β i * h i (affineMap (w i) (b i) x) -
              β i * Real.cos (affineMap (w i) (b i) x))| := by
        rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin Q, |β i * h i (affineMap (w i) (b i) x) -
          β i * Real.cos (affineMap (w i) (b i) x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin Q, |β i| * |h i (affineMap (w i) (b i) x) -
          Real.cos (affineMap (w i) (b i) x)| := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← mul_sub, abs_mul]
      _ ≤ ∑ i : Fin Q, |β i| * δ := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h := h_term_bound i
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = S * δ := by rw [hS_def, Finset.sum_mul]
  have h_Sδ_lt_ε : S * δ < ε := by
    rw [hδ_def]
    have h_pos : 0 < S + 1 := by linarith
    have h_eq : S * (ε / (S + 1)) = (S * ε) / (S + 1) := by ring
    rw [h_eq]
    rw [div_lt_iff₀ h_pos]
    nlinarith
  linarith

end HornikApproximation
