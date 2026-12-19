module

public import Mathlib

/-!
# Riesz–Kantorovich positive decomposition for continuous functionals on C(X, ℝ)

This file proves the Riesz–Kantorovich theorem: every continuous linear functional
`L : C(X, ℝ) →L[ℝ] ℝ` on a compact T2 space `X` can be decomposed as
`L = L₁ - L₂` where `L₁, L₂` are positive continuous linear functionals.

The proof follows the classical Riesz–Kantorovich construction:
1. For `f ≥ 0`, define `L⁺(f) = sup {L(g) | 0 ≤ g ≤ f}`.
2. Prove `L⁺` is additive and positively homogeneous on the positive cone
   (using the Riesz decomposition property of `C(X, ℝ)`).
3. Extend `L⁺` to all of `C(X, ℝ)` via `L⁺(f) = L⁺(f⁺) - L⁺(f⁻)`.
4. Show `L⁻ := L⁺ - L` is positive.
5. Package both as continuous linear maps using norm bounds.
-/

@[expose] public section

namespace CybenkoApproximation

open Set
open scoped Pointwise

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

noncomputable section

/-! ## Preliminary lemmas about the order and norm on C(X, ℝ) -/

section prelim

/-- If `0 ≤ g ≤ f` in `C(X, ℝ)` with `X` compact, then `‖g‖ ≤ ‖f‖`. -/
lemma norm_le_norm_of_nonneg_of_le {f g : C(X, ℝ)} (hg : 0 ≤ g) (hgf : g ≤ f) :
    ‖g‖ ≤ ‖f‖ := by
  have hf : 0 ≤ f := le_trans hg hgf
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr ?_
  intro x
  have hgx : 0 ≤ g x := hg x
  have hgfx : g x ≤ f x := hgf x
  have hfx_le : f x ≤ ‖f‖ := f.apply_le_norm x
  rw [Real.norm_eq_abs (g x), abs_of_nonneg hgx]
  linarith

/-- For `f : C(X, ℝ)`, we have `‖f⁺‖ ≤ ‖f‖`. -/
lemma norm_posPart_le (f : C(X, ℝ)) : ‖f⁺‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr ?_
  intro x
  have hpos : f⁺ x = max (f x) 0 := rfl
  rw [hpos, Real.norm_eq_abs]
  have h1 : |max (f x) 0| ≤ |f x| := by
    rcases le_total (f x) 0 with (h | h)
    · simp [h, abs_of_nonpos h]
    · simp [h, abs_of_nonneg h]
  have h2 : |f x| ≤ ‖f‖ := by
    have := f.norm_coe_le_norm x
    rwa [Real.norm_eq_abs] at this
  exact le_trans h1 h2

/-- For `f : C(X, ℝ)`, we have `‖f⁻‖ ≤ ‖f‖`. -/
lemma norm_negPart_le (f : C(X, ℝ)) : ‖f⁻‖ ≤ ‖f‖ := by
  have h : f⁻ = (-f)⁺ := by
    ext x; simp
  rw [h]
  calc
    ‖(-f)⁺‖ ≤ ‖-f‖ := norm_posPart_le (-f)
    _ = ‖f‖ := norm_neg _

/-- The identity `f = f⁺ - f⁻` for `f : C(X, ℝ)`. -/
lemma posPart_sub_negPart_eq (f : C(X, ℝ)) : f⁺ - f⁻ = f := by
  ext x; simp

/-- For `c ≥ 0` and `f : C(X, ℝ)`, we have `(c • f)⁺ = c • f⁺`. -/
lemma posPart_smul_of_nonneg' {c : ℝ} (hc : 0 ≤ c) (f : C(X, ℝ)) :
    (c • f)⁺ = c • f⁺ := by
  ext x
  have hpos : ∀ (g : C(X, ℝ)) (x : X), g⁺ x = max (g x) 0 := by intro g x; rfl
  rw [hpos (c • f) x, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, hpos f x]
  by_cases hfx : 0 ≤ f x
  · have hcfx : 0 ≤ c * f x := mul_nonneg hc hfx
    calc
      max (c * f x) 0 = c * f x := max_eq_left hcfx
      _ = c * max (f x) 0 := by rw [max_eq_left hfx]
  · have hfx' : f x ≤ 0 := by linarith
    have hcfx : c * f x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hfx'
    calc
      max (c * f x) 0 = 0 := max_eq_right hcfx
      _ = c * 0 := by ring
      _ = c * max (f x) 0 := by rw [max_eq_right hfx']

/-- For `c ≥ 0` and `f : C(X, ℝ)`, we have `(c • f)⁻ = c • f⁻`. -/
lemma negPart_smul_of_nonneg' {c : ℝ} (hc : 0 ≤ c) (f : C(X, ℝ)) :
    (c • f)⁻ = c • f⁻ := by
  ext x
  have hneg : ∀ (g : C(X, ℝ)) (x : X), g⁻ x = max (-g x) 0 := by intro g x; rfl
  rw [hneg (c • f) x, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, hneg f x]
  rw [← mul_neg c (f x)]
  by_cases hfx : 0 ≤ -f x
  · have hcfx : 0 ≤ c * (-f x) := mul_nonneg hc hfx
    calc
      max (c * (-f x)) 0 = c * (-f x) := max_eq_left hcfx
      _ = c * max (-f x) 0 := by rw [max_eq_left hfx]
  · have hfx' : -f x ≤ 0 := by linarith
    have hcfx : c * (-f x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hfx'
    calc
      max (c * (-f x)) 0 = 0 := max_eq_right hcfx
      _ = c * 0 := by ring
      _ = c * max (-f x) 0 := by rw [max_eq_right hfx']

/-- The key identity for additivity of the extension:
`(f + g)⁺ + f⁻ + g⁻ = (f + g)⁻ + f⁺ + g⁺`. -/
lemma posPart_add_negPart_add_eq (f g : C(X, ℝ)) :
    (f + g)⁺ + f⁻ + g⁻ = (f + g)⁻ + f⁺ + g⁺ := by
  have h_eq := posPart_sub_negPart_eq (f + g)
  rw [sub_eq_iff_eq_add] at h_eq
  have h_eq_f := posPart_sub_negPart_eq f
  have h_eq_g := posPart_sub_negPart_eq g
  calc
    (f + g)⁺ + f⁻ + g⁻ = ((f + g) + (f + g)⁻) + f⁻ + g⁻ := by rw [h_eq]
    _ = (f + g)⁻ + ((f + g) + f⁻ + g⁻) := by ring
    _ = (f + g)⁻ + (((f⁺ - f⁻) + (g⁺ - g⁻)) + f⁻ + g⁻) := by rw [h_eq_f, h_eq_g]
    _ = (f + g)⁻ + (f⁺ + g⁺) := by ring
    _ = (f + g)⁻ + f⁺ + g⁺ := by ring

end prelim

/-! ## The positive part `L⁺` on the positive cone -/

section positiveCone

variable (L : C(X, ℝ) →L[ℝ] ℝ)

/-- The set `{L(g) | 0 ≤ g ∧ g ≤ f}`. -/
def posSet (f : C(X, ℝ)) : Set ℝ :=
  {y | ∃ (g : C(X, ℝ)), 0 ≤ g ∧ g ≤ f ∧ L g = y}

/-- The set `posSet L f` is nonempty when `f ≥ 0` (contains `L(0) = 0`). -/
lemma posSet_nonempty {f : C(X, ℝ)} (hf : 0 ≤ f) : (posSet L f).Nonempty := by
  refine ⟨0, 0, le_refl _, hf, ?_⟩
  simp

/-- The set `posSet L f` is bounded above when `f ≥ 0`. -/
lemma posSet_bddAbove {f : C(X, ℝ)} (hf : 0 ≤ f) : BddAbove (posSet L f) := by
  refine ⟨‖L‖ * ‖f‖, ?_⟩
  rintro y ⟨g, hg_nonneg, hg_le, rfl⟩
  have h_norm_g : ‖g‖ ≤ ‖f‖ := norm_le_norm_of_nonneg_of_le hg_nonneg hg_le
  have hL : L g ≤ ‖L‖ * ‖g‖ := by
    have h' : L g ≤ |L g| := le_abs_self (L g)
    have h'' : |L g| ≤ ‖L‖ * ‖g‖ := by
      simpa [Real.norm_eq_abs] using L.le_opNorm g
    exact le_trans h' h''
  have h_nonneg_L : 0 ≤ ‖L‖ := norm_nonneg (L : C(X, ℝ) →L[ℝ] ℝ)
  exact le_trans hL (mul_le_mul_of_nonneg_left h_norm_g h_nonneg_L)

/-- The positive part of `L` on a function `f`:
`L⁺(f) = sup {L(g) | 0 ≤ g ≤ f}`. This is defined for all `f`, but the key
properties hold when `f ≥ 0`. -/
def posPartOnCone (f : C(X, ℝ)) : ℝ :=
  sSup (posSet L f)

/-- `L⁺(f)` is nonnegative for `f ≥ 0`. -/
lemma posPartOnCone_nonneg {f : C(X, ℝ)} (hf : 0 ≤ f) : 0 ≤ posPartOnCone L f := by
  rw [posPartOnCone]
  apply le_csSup (posSet_bddAbove L hf)
  refine ⟨0, le_refl _, hf, ?_⟩
  simp

/-- `L⁺(f) ≥ L(g)` for any `0 ≤ g ≤ f`. -/
lemma le_posPartOnCone {f g : C(X, ℝ)} (hf : 0 ≤ f) (hg : 0 ≤ g) (hgf : g ≤ f) :
    L g ≤ posPartOnCone L f := by
  rw [posPartOnCone]
  apply le_csSup (posSet_bddAbove L hf)
  exact ⟨g, hg, hgf, rfl⟩

/-- `L⁺(f) ≥ L(f)` for `f ≥ 0` (since `f` itself is in the set). -/
lemma L_le_posPartOnCone {f : C(X, ℝ)} (hf : 0 ≤ f) : L f ≤ posPartOnCone L f :=
  le_posPartOnCone L hf hf (le_refl f)

/-- `L⁺(f) ≤ ‖L‖ * ‖f‖` for `f ≥ 0`. -/
lemma posPartOnCone_le_norm_mul_norm {f : C(X, ℝ)} (hf : 0 ≤ f) :
    posPartOnCone L f ≤ ‖L‖ * ‖f‖ := by
  rw [posPartOnCone]
  apply csSup_le (posSet_nonempty L hf)
  rintro y ⟨g, hg_nonneg, hg_le, rfl⟩
  have h_norm_g : ‖g‖ ≤ ‖f‖ := norm_le_norm_of_nonneg_of_le hg_nonneg hg_le
  have hL : L g ≤ ‖L‖ * ‖g‖ := by
    have h' : L g ≤ |L g| := le_abs_self (L g)
    have h'' : |L g| ≤ ‖L‖ * ‖g‖ := by
      simpa [Real.norm_eq_abs] using L.le_opNorm g
    exact le_trans h' h''
  have h_nonneg_L : 0 ≤ ‖L‖ := norm_nonneg (L : C(X, ℝ) →L[ℝ] ℝ)
  exact le_trans hL (mul_le_mul_of_nonneg_left h_norm_g h_nonneg_L)

/-- `L⁺(0) = 0`. -/
lemma posPartOnCone_zero : posPartOnCone L 0 = 0 := by
  apply le_antisymm
  · rw [posPartOnCone]
    apply csSup_le (posSet_nonempty L (le_refl 0))
    rintro y ⟨g, hg_nonneg, hg_le, rfl⟩
    have : g = 0 := le_antisymm hg_le hg_nonneg
    subst this; simp
  · exact posPartOnCone_nonneg L (le_refl 0)

/-- Monotonicity of `L⁺` on the cone: if `0 ≤ f ≤ f'` then `L⁺(f) ≤ L⁺(f')`. -/
lemma posPartOnCone_mono {f f' : C(X, ℝ)} (hf : 0 ≤ f) (hf' : 0 ≤ f') (hff' : f ≤ f') :
    posPartOnCone L f ≤ posPartOnCone L f' := by
  rw [posPartOnCone, posPartOnCone]
  apply csSup_le_csSup (posSet_bddAbove L hf') (posSet_nonempty L hf)
  rintro y ⟨g, hg_nonneg, hg_le, rfl⟩
  exact ⟨g, hg_nonneg, le_trans hg_le hff', rfl⟩

/-! ### Riesz decomposition and additivity on the positive cone -/

/-- The Riesz decomposition: if `0 ≤ h ≤ f + g` with `f, g ≥ 0`, then we can write
`h = h₁ + h₂` with `0 ≤ h₁ ≤ f` and `0 ≤ h₂ ≤ g`. -/
lemma riesz_decomposition {f g h : C(X, ℝ)} (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hhle : h ≤ f + g) :
    ∃ (h₁ h₂ : C(X, ℝ)), 0 ≤ h₁ ∧ h₁ ≤ f ∧ 0 ≤ h₂ ∧ h₂ ≤ g ∧ h = h₁ + h₂ := by
  set h₁ := h ⊓ f with hh₁_def
  set h₂ := h - h₁ with hh₂_def
  refine ⟨h₁, h₂, ?_, ?_, ?_, ?_, ?_⟩
  · -- 0 ≤ h₁
    intro x
    have hx : 0 ≤ h x := hh x
    have hfx : 0 ≤ f x := hf x
    -- h₁ x = min (h x) (f x) ≥ 0
    have : h₁ x = min (h x) (f x) := rfl
    simpa [this] using le_min hx hfx
  · -- h₁ ≤ f
    intro x
    have : h₁ x = min (h x) (f x) := rfl
    simpa [this] using min_le_right (h x) (f x)
  · -- 0 ≤ h₂
    intro x
    have hle : h₁ x ≤ h x := by
      have : h₁ x = min (h x) (f x) := rfl
      simpa [this] using min_le_left (h x) (f x)
    -- h₂ x = h x - h₁ x ≥ 0
    simp [hh₂_def, hle]
  · -- h₂ ≤ g
    intro x
    have hh_x : h x ≤ f x + g x := hhle x
    have hg_x : 0 ≤ g x := hg x
    -- h₂ x = h x - h₁ x = h x - min (h x) (f x) = max (h x - f x) 0
    -- We need: max (h x - f x) 0 ≤ g x
    have h_sub : h x - f x ≤ g x := by linarith
    have h_goal : h₂ x ≤ g x := by
      -- h₂ x = h x - min (h x) (f x)
      -- We use the identity: a - min a b = max (a - b) 0
      have h_eq : h₂ x = max (h x - f x) 0 := by
        dsimp [h₂, h₁]
        -- h₂ = h - (h ⊓ f), so h₂ x = h x - (h ⊓ f) x = h x - min (h x) (f x)
        -- And h x - min (h x) (f x) = max (h x - f x) 0
        simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
        -- Actually, let's use the lemma `sub_min_eq_max_sub` or compute directly
        -- h x - min (h x) (f x) = max (h x - h x) (h x - f x) = max 0 (h x - f x)
        -- This is true by the identity: a - min a b = max (a - a) (a - b) = max 0 (a - b)
        -- But we can also use: `by linarith` after case splitting
        by_cases hle : h x ≤ f x
        · -- then min (h x) (f x) = h x, so h x - min = 0 = max (h x - f x) 0
          simp [hle, max_eq_right (by linarith : h x - f x ≤ 0)]
        · -- then min (h x) (f x) = f x, so h x - min = h x - f x = max (h x - f x) 0
          have hle' : f x ≤ h x := by linarith
          simp [hle', max_eq_left (by linarith : 0 ≤ h x - f x)]
      rw [h_eq]
      exact max_le h_sub hg_x
    exact h_goal
  · -- h = h₁ + h₂
    simp [hh₁_def, hh₂_def]

/-- The sumset inclusion: `posSet L f + posSet L g ⊆ posSet L (f + g)`. -/
lemma posSet_add_subset {f g : C(X, ℝ)} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    posSet L f + posSet L g ⊆ posSet L (f + g) := by
  rintro y ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  rcases hy₁ with ⟨g₁, hg₁_nonneg, hg₁_le, rfl⟩
  rcases hy₂ with ⟨g₂, hg₂_nonneg, hg₂_le, rfl⟩
  refine ⟨g₁ + g₂, add_nonneg hg₁_nonneg hg₂_nonneg, add_le_add hg₁_le hg₂_le, ?_⟩
  simp [map_add]

/-- Additivity of `L⁺` on the positive cone: `L⁺(f + g) = L⁺(f) + L⁺(g)` for `f, g ≥ 0`. -/
lemma posPartOnCone_add {f g : C(X, ℝ)} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    posPartOnCone L (f + g) = posPartOnCone L f + posPartOnCone L g := by
  apply le_antisymm
  · -- L⁺(f+g) ≤ L⁺(f) + L⁺(g)  (using Riesz decomposition)
    rw [posPartOnCone]
    apply csSup_le (posSet_nonempty L (add_nonneg hf hg))
    rintro y ⟨h, hh_nonneg, hh_le, rfl⟩
    obtain ⟨h₁, h₂, hh₁_nonneg, hh₁_le, hh₂_nonneg, hh₂_le, hh_eq⟩ :=
      riesz_decomposition hf hg hh_nonneg hh_le
    have hL : L h = L h₁ + L h₂ := by rw [hh_eq, map_add]
    rw [hL]
    have h1 : L h₁ ≤ posPartOnCone L f :=
      le_posPartOnCone L hf hh₁_nonneg hh₁_le
    have h2 : L h₂ ≤ posPartOnCone L g :=
      le_posPartOnCone L hg hh₂_nonneg hh₂_le
    linarith
  · -- L⁺(f) + L⁺(g) ≤ L⁺(f+g)  (using csSup_add)
    rw [posPartOnCone, posPartOnCone, posPartOnCone]
    have h_add_eq : sSup (posSet L f + posSet L g) =
        sSup (posSet L f) + sSup (posSet L g) :=
      csSup_add (posSet_nonempty L hf) (posSet_bddAbove L hf)
        (posSet_nonempty L hg) (posSet_bddAbove L hg)
    rw [← h_add_eq]
    refine csSup_le_csSup (posSet_bddAbove L (add_nonneg hf hg)) ?_ (posSet_add_subset L hf hg)
    rcases posSet_nonempty L hf with ⟨y₁, hy₁⟩
    rcases posSet_nonempty L hg with ⟨y₂, hy₂⟩
    exact ⟨y₁ + y₂, y₁, hy₁, y₂, hy₂, rfl⟩

/-! ### Positive homogeneity on the positive cone -/

/-- The scaling relation: `posSet L (c • f) = c • posSet L f` for `c > 0`, `f ≥ 0`. -/
lemma posSet_smul_eq {c : ℝ} (hc : 0 < c) {f : C(X, ℝ)} (hf : 0 ≤ f) :
    posSet L (c • f) = c • posSet L f := by
  ext y
  constructor
  · rintro ⟨g, hg_nonneg, hg_le, rfl⟩
    set h := c⁻¹ • g with hh_def
    have hh_nonneg : 0 ≤ h := by
      intro x
      have hpos_inv : 0 ≤ c⁻¹ := by positivity
      have hgx : 0 ≤ g x := hg_nonneg x
      -- h x = c⁻¹ * g x ≥ 0
      dsimp [h]
      simp [smul_apply, smul_eq_mul, mul_nonneg hpos_inv hgx]
    have hh_le : h ≤ f := by
      intro x
      have hgx : g x ≤ (c • f) x := hg_le x
      -- hgx : g x ≤ c * f x
      -- goal: h x ≤ f x, i.e., c⁻¹ * g x ≤ f x
      dsimp [h]
      simp [smul_apply, smul_eq_mul] at hgx ⊢
      calc
        c⁻¹ * g x ≤ c⁻¹ * (c * f x) :=
          mul_le_mul_of_nonneg_left hgx (by positivity)
        _ = (c⁻¹ * c) * f x := by ring
        _ = 1 * f x := by simp [hc.ne.symm]
        _ = f x := by simp
    refine ⟨L h, ⟨h, hh_nonneg, hh_le, rfl⟩, ?_⟩
    -- L g = c * L h
    dsimp [h]
    simp [map_smul, smul_smul, hc.ne.symm]
  · rintro ⟨y', ⟨g, hg_nonneg, hg_le, rfl⟩, rfl⟩
    refine ⟨c • g, ?_, ?_, ?_⟩
    · -- 0 ≤ c • g
      intro x
      have hgx : 0 ≤ g x := hg_nonneg x
      simp [smul_apply, smul_eq_mul, mul_nonneg hc.le hgx]
    · -- c • g ≤ c • f
      intro x
      have hgx : g x ≤ f x := hg_le x
      simp [smul_apply, smul_eq_mul, mul_le_mul_of_nonneg_left hgx hc.le]
    · -- L (c • g) = c * L g
      simp [map_smul]

/-- Positive homogeneity of `L⁺` on the cone: `L⁺(c • f) = c * L⁺(f)` for `c ≥ 0`, `f ≥ 0`. -/
lemma posPartOnCone_smul {c : ℝ} (hc : 0 ≤ c) {f : C(X, ℝ)} (hf : 0 ≤ f) :
    posPartOnCone L (c • f) = c * posPartOnCone L f := by
  rcases eq_or_lt_of_le hc with (rfl | hc_pos)
  · simp [posPartOnCone_zero L]
  · rw [posPartOnCone, posPartOnCone, posSet_smul_eq L hc_pos hf]
    rw [Real.sSup_smul_of_nonneg hc (posSet L f)]
    rfl

end positiveCone

/-! ## Extension of `L⁺` to all of C(X, ℝ) -/

section extension

variable (L : C(X, ℝ) →L[ℝ] ℝ)

/-- The extension of `L⁺` to all functions: `L⁺(f) = L⁺(f⁺) - L⁺(f⁻)`. -/
def Lpos (f : C(X, ℝ)) : ℝ :=
  posPartOnCone L f⁺ - posPartOnCone L f⁻

/-- `Lpos L` agrees with `posPartOnCone L` on nonnegative functions. -/
lemma Lpos_eq_posPartOnCone {f : C(X, ℝ)} (hf : 0 ≤ f) :
    Lpos L f = posPartOnCone L f := by
  rw [Lpos]
  have hpos : f⁺ = f := by
    ext x
    have hfx : 0 ≤ f x := hf x
    -- f⁺ x = max (f x) 0 = f x since f x ≥ 0
    show f⁺ x = f x
    rw [show f⁺ x = max (f x) 0 from rfl, max_eq_left hfx]
  have hneg : f⁻ = 0 := by
    ext x
    have hfx : 0 ≤ f x := hf x
    -- f⁻ x = max (-f x) 0 = 0 since -f x ≤ 0
    show f⁻ x = (0 : C(X, ℝ)) x
    rw [show f⁻ x = max (-f x) 0 from rfl, max_eq_right (by linarith : -f x ≤ 0), zero_apply]
  rw [hpos, hneg, posPartOnCone_zero L, sub_zero]

/-- `Lpos L 0 = 0`. -/
lemma Lpos_zero : Lpos L 0 = 0 := by
  rw [Lpos_eq_posPartOnCone L (le_refl 0), posPartOnCone_zero L]

/-- `Lpos L` is nonnegative on nonnegative functions. -/
lemma Lpos_nonneg {f : C(X, ℝ)} (hf : 0 ≤ f) : 0 ≤ Lpos L f := by
  rw [Lpos_eq_posPartOnCone L hf]
  exact posPartOnCone_nonneg L hf

/-- `Lpos L f ≥ L f` for `f ≥ 0`. -/
lemma L_le_Lpos {f : C(X, ℝ)} (hf : 0 ≤ f) : L f ≤ Lpos L f := by
  rw [Lpos_eq_posPartOnCone L hf]
  exact L_le_posPartOnCone L hf

/-- Additivity of `Lpos L`: `Lpos L (f + g) = Lpos L f + Lpos L g`. -/
lemma Lpos_add (f g : C(X, ℝ)) : Lpos L (f + g) = Lpos L f + Lpos L g := by
  rw [Lpos, Lpos, Lpos]
  have h_eq := posPart_add_negPart_add_eq f g
  -- h_eq: (f + g)⁺ + f⁻ + g⁻ = (f + g)⁻ + f⁺ + g⁺
  have hL_eq : posPartOnCone L ((f + g)⁺ + f⁻ + g⁻) =
      posPartOnCone L ((f + g)⁻ + f⁺ + g⁺) := by
    rw [h_eq]
  -- Expand both sides using posPartOnCone_add
  have hpos1 : 0 ≤ (f + g)⁺ + f⁻ := add_nonneg (posPart_nonneg _) (negPart_nonneg _)
  have hpos2 : 0 ≤ g⁻ := negPart_nonneg _
  have hpos3 : 0 ≤ (f + g)⁺ := posPart_nonneg _
  have hpos4 : 0 ≤ f⁻ := negPart_nonneg _
  have hpos5 : 0 ≤ (f + g)⁻ + f⁺ := add_nonneg (negPart_nonneg _) (posPart_nonneg _)
  have hpos6 : 0 ≤ g⁺ := posPart_nonneg _
  have hpos7 : 0 ≤ (f + g)⁻ := negPart_nonneg _
  have hpos8 : 0 ≤ f⁺ := posPart_nonneg _
  rw [posPartOnCone_add L hpos1 hpos2,
    posPartOnCone_add L hpos3 hpos4,
    posPartOnCone_add L hpos5 hpos6,
    posPartOnCone_add L hpos7 hpos8] at hL_eq
  linarith

/-- Homogeneity of `Lpos L` for nonnegative scalars. -/
lemma Lpos_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (f : C(X, ℝ)) :
    Lpos L (c • f) = c * Lpos L f := by
  rw [Lpos, Lpos]
  rw [posPart_smul_of_nonneg' hc f, negPart_smul_of_nonneg' hc f]
  rw [posPartOnCone_smul L hc (posPart_nonneg _),
    posPartOnCone_smul L hc (negPart_nonneg _)]
  ring

/-- `Lpos L (-f) = - Lpos L f`. -/
lemma Lpos_neg (f : C(X, ℝ)) : Lpos L (-f) = -Lpos L f := by
  have h := Lpos_add L f (-f)
  rw [add_neg_cancel, Lpos_zero L] at h
  linarith

/-- Homogeneity of `Lpos L` for all real scalars. -/
lemma Lpos_smul (c : ℝ) (f : C(X, ℝ)) : Lpos L (c • f) = c * Lpos L f := by
  by_cases hc : 0 ≤ c
  · exact Lpos_smul_of_nonneg L hc f
  · have hc' : 0 ≤ -c := by linarith
    have h := Lpos_smul_of_nonneg L hc' (-f)
    -- h: Lpos L ((-c) • (-f)) = (-c) * Lpos L (-f)
    -- (-c) • (-f) = c • f
    -- Lpos L (-f) = -Lpos L f
    have h_neg_smul : (-c) • (-f) = c • f := by
      simp [smul_smul]
    rw [h_neg_smul, Lpos_neg L f] at h
    rw [h]
    ring

/-- `Lpos L` is bounded: `|Lpos L f| ≤ ‖L‖ * ‖f‖`. -/
lemma abs_Lpos_le (f : C(X, ℝ)) : |Lpos L f| ≤ ‖L‖ * ‖f‖ := by
  rw [Lpos]
  have h_nonneg_L : 0 ≤ ‖L‖ := norm_nonneg (L : C(X, ℝ) →L[ℝ] ℝ)
  have h1 : 0 ≤ posPartOnCone L f⁺ :=
    posPartOnCone_nonneg L (posPart_nonneg _)
  have h2 : 0 ≤ posPartOnCone L f⁻ :=
    posPartOnCone_nonneg L (negPart_nonneg _)
  have h1_le : posPartOnCone L f⁺ ≤ ‖L‖ * ‖f⁺‖ :=
    posPartOnCone_le_norm_mul_norm L (posPart_nonneg _)
  have h2_le : posPartOnCone L f⁻ ≤ ‖L‖ * ‖f⁻‖ :=
    posPartOnCone_le_norm_mul_norm L (negPart_nonneg _)
  have h_norm_pos : ‖f⁺‖ ≤ ‖f‖ := norm_posPart_le f
  have h_norm_neg : ‖f⁻‖ ≤ ‖f‖ := norm_negPart_le f
  have h_upper : posPartOnCone L f⁺ - posPartOnCone L f⁻ ≤ ‖L‖ * ‖f‖ := by
    have h : posPartOnCone L f⁺ - posPartOnCone L f⁻ ≤ posPartOnCone L f⁺ := by linarith
    have h' : posPartOnCone L f⁺ ≤ ‖L‖ * ‖f⁺‖ := h1_le
    have h'' : ‖L‖ * ‖f⁺‖ ≤ ‖L‖ * ‖f‖ :=
      mul_le_mul_of_nonneg_left h_norm_pos h_nonneg_L
    linarith
  have h_lower : -(‖L‖ * ‖f‖) ≤ posPartOnCone L f⁺ - posPartOnCone L f⁻ := by
    have h : -(posPartOnCone L f⁻) ≤ posPartOnCone L f⁺ - posPartOnCone L f⁻ := by linarith
    have h' : posPartOnCone L f⁻ ≤ ‖L‖ * ‖f⁻‖ := h2_le
    have h'' : ‖L‖ * ‖f⁻‖ ≤ ‖L‖ * ‖f‖ :=
      mul_le_mul_of_nonneg_left h_norm_neg h_nonneg_L
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- `Lpos L` is a continuous linear map. -/
def LposCLM : C(X, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := Lpos L
      map_add' := Lpos_add L
      map_smul' := Lpos_smul L }
    ‖L‖
    (by
      intro f
      rw [Real.norm_eq_abs]
      exact abs_Lpos_le L f)

/-- The action of `LposCLM L` is `Lpos L`. -/
@[simp]
lemma LposCLM_apply (f : C(X, ℝ)) : LposCLM L f = Lpos L f := rfl

/-- `LposCLM L` is positive: `0 ≤ f` implies `0 ≤ LposCLM L f`. -/
lemma LposCLM_nonneg {f : C(X, ℝ)} (hf : 0 ≤ f) : 0 ≤ LposCLM L f := by
  rw [LposCLM_apply]
  exact Lpos_nonneg L hf

/-! ### The negative part `L⁻ = L⁺ - L` -/

/-- The negative part `L⁻(f) = L⁺(f) - L(f)`. -/
def Lneg (f : C(X, ℝ)) : ℝ :=
  Lpos L f - L f

/-- `Lneg L` is nonnegative on nonnegative functions. -/
lemma Lneg_nonneg {f : C(X, ℝ)} (hf : 0 ≤ f) : 0 ≤ Lneg L f := by
  rw [Lneg]
  have h := L_le_Lpos L hf
  linarith

/-- `Lneg L` is additive. -/
lemma Lneg_add (f g : C(X, ℝ)) : Lneg L (f + g) = Lneg L f + Lneg L g := by
  rw [Lneg, Lneg, Lneg]
  rw [Lpos_add L f g, map_add L f g]
  ring

/-- `Lneg L` is homogeneous. -/
lemma Lneg_smul (c : ℝ) (f : C(X, ℝ)) : Lneg L (c • f) = c * Lneg L f := by
  rw [Lneg, Lneg]
  rw [Lpos_smul L c f, map_smul L c f]
  ring

/-- `Lneg L` is bounded. -/
lemma abs_Lneg_le (f : C(X, ℝ)) : |Lneg L f| ≤ (‖L‖ + ‖L‖) * ‖f‖ := by
  rw [Lneg]
  have h1 : |Lpos L f| ≤ ‖L‖ * ‖f‖ := abs_Lpos_le L f
  have h2 : |L f| ≤ ‖L‖ * ‖f‖ := by
    have := L.le_opNorm f
    simpa [Real.norm_eq_abs] using this
  calc
    |Lpos L f - L f| ≤ |Lpos L f| + |L f| := abs_sub _ _
    _ ≤ ‖L‖ * ‖f‖ + ‖L‖ * ‖f‖ := by nlinarith
    _ = (‖L‖ + ‖L‖) * ‖f‖ := by ring

/-- `Lneg L` as a continuous linear map. -/
def LnegCLM : C(X, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := Lneg L
      map_add' := Lneg_add L
      map_smul' := Lneg_smul L }
    (‖L‖ + ‖L‖)
    (by
      intro f
      rw [Real.norm_eq_abs]
      exact abs_Lneg_le L f)

/-- The action of `LnegCLM L` is `Lneg L`. -/
@[simp]
lemma LnegCLM_apply (f : C(X, ℝ)) : LnegCLM L f = Lneg L f := rfl

/-- `LnegCLM L` is positive: `0 ≤ f` implies `0 ≤ LnegCLM L f`. -/
lemma LnegCLM_nonneg {f : C(X, ℝ)} (hf : 0 ≤ f) : 0 ≤ LnegCLM L f := by
  rw [LnegCLM_apply]
  exact Lneg_nonneg L hf

/-- The decomposition: `L f = LposCLM L f - LnegCLM L f`. -/
lemma decomposition (f : C(X, ℝ)) : L f = LposCLM L f - LnegCLM L f := by
  rw [LposCLM_apply, LnegCLM_apply, Lneg]
  ring

end extension

/-! ## Main theorem -/

/-- **Riesz–Kantorovich theorem**: Every continuous linear functional `L` on `C(X, ℝ)`
for a compact T2 space `X` can be decomposed as `L = L₁ - L₂` where `L₁, L₂` are
positive continuous linear functionals. -/
theorem exists_positive_decomposition (L : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ (L₁ L₂ : C(X, ℝ) →L[ℝ] ℝ),
      (∀ f, 0 ≤ f → 0 ≤ L₁ f) ∧ (∀ f, 0 ≤ f → 0 ≤ L₂ f) ∧ ∀ f, L f = L₁ f - L₂ f := by
  refine ⟨LposCLM L, LnegCLM L, ?_, ?_, ?_⟩
  · intro f hf; exact LposCLM_nonneg L hf
  · intro f hf; exact LnegCLM_nonneg L hf
  · intro f; exact decomposition L f

end

end CybenkoApproximation
