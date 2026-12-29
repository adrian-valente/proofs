module

public import LeshnoNonpolynomial.Basic

/-!
# Compactness helpers

Small lemmas about boundedness of compact sets and of continuous functions on
compact sets, shared by the Step 3 and Step 4 formalizations.
-/

@[expose] public section

namespace LeshnoNonpolynomial

open Set

/-- A compact set of reals is bounded in absolute value by a positive constant. -/
theorem IsCompact.exists_abs_le {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, |x| ≤ C := by
  rcases hK.bddAbove with ⟨a, ha⟩
  rcases hK.bddBelow with ⟨b, hb⟩
  refine ⟨max |a| |b| + 1, by positivity, fun x hx => ?_⟩
  have hxa : x ≤ a := ha hx
  have hxb : b ≤ x := hb hx
  have ha' : a ≤ max |a| |b| + 1 := by
    have h1 : a ≤ |a| := le_abs_self a
    have h2 : |a| ≤ max |a| |b| := le_max_left _ _
    linarith
  have hb' : -(max |a| |b| + 1) ≤ b := by
    have h1 : -|b| ≤ b := neg_abs_le b
    have h2 : |b| ≤ max |a| |b| := le_max_right _ _
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- A continuous real-valued function is bounded in absolute value on a compact set. -/
theorem IsCompact.exists_forall_abs_le {K : Set ℝ} (hK : IsCompact K) {f : ℝ → ℝ}
    (hf : Continuous f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, |f x| ≤ M := by
  have himg : IsCompact (f '' K) := hK.image hf
  rcases IsCompact.exists_abs_le himg with ⟨M, hMpos, hM⟩
  refine ⟨M, hMpos.le, fun x hx => hM (f x) ⟨x, hx, rfl⟩⟩

end LeshnoNonpolynomial
