module

public import HornikApproximation.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Hornik (1989), Theorem 2.1: Stone-Weierstrass for ΣΠ networks

This file proves that for any continuous nonconstant activation `G`,
the class `ΣΠ'(G)` is uniformly dense on compacta in `C'`.

The proof follows the paper's appendix: apply the Stone-Weierstrass theorem.
For any compact `K ⊆ ℝ^r`:
1. `ΣΠ'(G)` is an algebra (closed under addition, multiplication, scalar multiplication)
2. `ΣΠ'(G)` separates points (since `G` is nonconstant)
3. `ΣΠ'(G)` contains all constant functions (since `G` is nonconstant, hence not identically zero)

We use mathlib's `ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints`
which is the Stone-Weierstrass theorem for compact subsets of a (not necessarily compact) space.
-/

@[expose] public section

namespace HornikApproximation

open Filter Set Metric
open scoped Topology

variable {r : ℕ}

/-! ## Preliminary lemmas about nonconstant functions -/

/-- If `G : ℝ → ℝ` is nonconstant, there exist `a`, `b` with `G a ≠ G b`. -/
theorem exists_ne_of_nonconstant {G : ℝ → ℝ} (hG : ¬ ∀ a b, G a = G b) :
    ∃ a b, G a ≠ G b := by
  push Not at hG
  exact hG

/-- If `G : ℝ → ℝ` is nonconstant, there exists `c` with `G c ≠ 0`.
This is because if `G` were identically zero, it would be constant. -/
theorem exists_ne_zero_of_nonconstant {G : ℝ → ℝ} (hG : ¬ ∀ a b, G a = G b) :
    ∃ c : ℝ, G c ≠ 0 := by
  rcases exists_ne_of_nonconstant hG with ⟨a, b, hne⟩
  by_contra! h
  apply hne
  rw [h a, h b]

/-! ## Closure of `ΣΠ'(G)` under algebra operations -/

/-- `ΣΠ'(G)` is closed under addition: the sum of two ΣΠ networks is a ΣΠ network.

We construct the sum directly on `Fin (N₁ + N₂)` using `Fin.addCases` for the non-dependent
components and `Fin.addCases` with `Fin.cast` for the dependent components `w` and `b`.
The equality proof uses `Fin.sum_univ_add` and `Fintype.prod_equiv` with `finCongr`. -/
theorem sigmaPiClass_add {G : ℝ → ℝ} {f g : (Fin r → ℝ) → ℝ}
    (hf : f ∈ sigmaPiClass G r) (hg : g ∈ sigmaPiClass G r) :
    f + g ∈ sigmaPiClass G r := by
  rcases hf with ⟨N₁, β₁, l₁, w₁, b₁, rfl⟩
  rcases hg with ⟨N₂, β₂, l₂, w₂, b₂, rfl⟩
  set N := N₁ + N₂ with hN
  -- Define the components on Fin (N₁ + N₂) using Fin.addCases
  let l : Fin N → ℕ := Fin.addCases l₁ l₂
  have hl_left (i : Fin N₁) : l (Fin.castAdd N₂ i) = l₁ i := by simp [l]
  have hl_right (i : Fin N₂) : l (Fin.natAdd N₁ i) = l₂ i := by simp [l]
  let β : Fin N → ℝ := Fin.addCases β₁ β₂
  let w : (j : Fin N) → Fin (l j) → Fin r → ℝ :=
    Fin.addCases (motive := fun j => Fin (l j) → Fin r → ℝ)
      (fun i k => w₁ i (Fin.cast (hl_left i) k))
      (fun i k => w₂ i (Fin.cast (hl_right i) k))
  let b : (j : Fin N) → Fin (l j) → ℝ :=
    Fin.addCases (motive := fun j => Fin (l j) → ℝ)
      (fun i k => b₁ i (Fin.cast (hl_left i) k))
      (fun i k => b₂ i (Fin.cast (hl_right i) k))
  refine ⟨N, β, l, w, b, ?_⟩
  ext x
  simp only [sigmaPiNetworkAffine, sigmaPiNetwork, β, l, w, b, Pi.add_apply]
  -- Goal: (∑ j₁, β₁ j₁ * ...) + (∑ j₂, β₂ j₂ * ...) = ∑ j : Fin N, β j * ...
  -- Rewrite RHS using Fin.sum_univ_add
  rw [Fin.sum_univ_add (f := fun j => β j * ∏ k : Fin (l j), G (affineMap (w j k) (b j k) x))]
  -- Now RHS = (∑ i : Fin N₁, β (castAdd N₂ i) * ...) + (∑ i : Fin N₂, β (natAdd N₁ i) * ...)
  -- Both sides are sums of two terms; use congr to split
  congr 1
  · -- First sum: over Fin N₁ via castAdd
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [β, w, b, Fin.addCases_left]
    let f : Fin (l (Fin.castAdd N₂ i)) → ℝ := fun k =>
      G (affineMap (w₁ i (Fin.cast (hl_left i) k)) (b₁ i (Fin.cast (hl_left i) k)) x)
    let g : Fin (l₁ i) → ℝ := fun k =>
      G (affineMap (w₁ i k) (b₁ i k) x)
    have h_prod : (∏ k : Fin (l (Fin.castAdd N₂ i)), f k) = (∏ k : Fin (l₁ i), g k) :=
      Fintype.prod_equiv (finCongr (hl_left i)) f g (fun k => rfl)
    rw [h_prod]
  · -- Second sum: over Fin N₂ via natAdd
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [β, w, b, Fin.addCases_right]
    let f : Fin (l (Fin.natAdd N₁ i)) → ℝ := fun k =>
      G (affineMap (w₂ i (Fin.cast (hl_right i) k)) (b₂ i (Fin.cast (hl_right i) k)) x)
    let g : Fin (l₂ i) → ℝ := fun k =>
      G (affineMap (w₂ i k) (b₂ i k) x)
    have h_prod : (∏ k : Fin (l (Fin.natAdd N₁ i)), f k) = (∏ k : Fin (l₂ i), g k) :=
      Fintype.prod_equiv (finCongr (hl_right i)) f g (fun k => rfl)
    rw [h_prod]

/-- `ΣΠ'(G)` is closed under scalar multiplication. -/
theorem sigmaPiClass_smul {G : ℝ → ℝ} (c : ℝ) {f : (Fin r → ℝ) → ℝ}
    (hf : f ∈ sigmaPiClass G r) :
    c • f ∈ sigmaPiClass G r := by
  rcases hf with ⟨N, β, l, w, b, rfl⟩
  refine ⟨N, fun j => c * β j, l, w, b, ?_⟩
  ext x
  simp [sigmaPiNetworkAffine, sigmaPiNetwork, Finset.mul_sum, smul_eq_mul, mul_assoc]

/-- `ΣΠ'(G)` is closed under multiplication: the product of two ΣΠ networks is a ΣΠ network.

We construct the product on `Fin (N₁ * N₂)` using `finProdFinEquiv` for the outer index
and `finSumFinEquiv` for each inner product. The equality proof expands the product of sums
into a double sum, reindexes via the equivalences, and uses `Fintype.prod_sum_type`. -/
theorem sigmaPiClass_mul {G : ℝ → ℝ} {f g : (Fin r → ℝ) → ℝ}
    (hf : f ∈ sigmaPiClass G r) (hg : g ∈ sigmaPiClass G r) :
    f * g ∈ sigmaPiClass G r := by
  rcases hf with ⟨N₁, β₁, l₁, w₁, b₁, rfl⟩
  rcases hg with ⟨N₂, β₂, l₂, w₂, b₂, rfl⟩
  set N := N₁ * N₂ with hN
  -- Outer equivalence: Fin N₁ × Fin N₂ ≃ Fin (N₁ * N₂)
  let e_outer := finProdFinEquiv (m := N₁) (n := N₂)
  -- For each j : Fin N, let p = e_outer.symm j = (j₁, j₂)
  -- Inner equivalence for each j: Fin (l₁ j₁) ⊕ Fin (l₂ j₂) ≃ Fin (l₁ j₁ + l₂ j₂)
  let l : Fin N → ℕ := fun j => l₁ ((e_outer.symm j).1) + l₂ ((e_outer.symm j).2)
  let e_inner (j : Fin N) := finSumFinEquiv (m := l₁ ((e_outer.symm j).1)) (n := l₂ ((e_outer.symm j).2))
  -- e_inner j : Fin (l₁ j₁) ⊕ Fin (l₂ j₂) ≃ Fin (l₁ j₁ + l₂ j₂) = Fin (l j)
  have hl_inner (j : Fin N) : l j = l₁ ((e_outer.symm j).1) + l₂ ((e_outer.symm j).2) := rfl
  let β : Fin N → ℝ := fun j => β₁ ((e_outer.symm j).1) * β₂ ((e_outer.symm j).2)
  let w : (j : Fin N) → Fin (l j) → Fin r → ℝ := fun j k =>
    match (e_inner j).symm k with
    | Sum.inl k₁ => w₁ ((e_outer.symm j).1) k₁
    | Sum.inr k₂ => w₂ ((e_outer.symm j).2) k₂
  let b : (j : Fin N) → Fin (l j) → ℝ := fun j k =>
    match (e_inner j).symm k with
    | Sum.inl k₁ => b₁ ((e_outer.symm j).1) k₁
    | Sum.inr k₂ => b₂ ((e_outer.symm j).2) k₂
  refine ⟨N, β, l, w, b, ?_⟩
  ext x
  rw [Pi.mul_apply]
  simp only [sigmaPiNetworkAffine, sigmaPiNetwork, β, l, w, b]
  -- Goal: (∑ j₁, β₁ j₁ * P₁ j₁) * (∑ j₂, β₂ j₂ * P₂ j₂) = ∑ j : Fin N, β j * Q j
  -- where P₁ j₁ = ∏ k₁, G(A₁ j₁ k₁ x), P₂ j₂ = ∏ k₂, G(A₂ j₂ k₂ x), Q j = ∏ k, G(A' j k x)
  -- Use Fintype.sum_mul_sum to expand product of sums
  rw [Fintype.sum_mul_sum]
  -- Goal: ∑ j₁, ∑ j₂, (β₁ j₁ * P₁ j₁) * (β₂ j₂ * P₂ j₂) = ∑ j, β j * Q j
  -- Combine double sum into sum over product type
  rw [← Fintype.sum_prod_type']
  -- Goal: ∑ p : Fin N₁ × Fin N₂, (β₁ p.1 * P₁ p.1) * (β₂ p.2 * P₂ p.2) = ∑ j, β j * Q j
  -- Reindex RHS via e_outer.symm using Fintype.sum_equiv
  let f : Fin N → ℝ := fun j => β j * ∏ k : Fin (l j), G (affineMap (w j k) (b j k) x)
  let g : Fin N₁ × Fin N₂ → ℝ := fun p =>
    (β₁ p.1 * ∏ k : Fin (l₁ p.1), G (affineMap (w₁ p.1 k) (b₁ p.1 k) x)) *
    (β₂ p.2 * ∏ k : Fin (l₂ p.2), G (affineMap (w₂ p.2 k) (b₂ p.2 k) x))
  have h_term : ∀ j, f j = g (e_outer.symm j) := by
    intro j
    dsimp [f, g, β, l, w, b]
    set j₁ := (e_outer.symm j).1 with hj₁
    set j₂ := (e_outer.symm j).2 with hj₂
    rw [Fin.prod_univ_add]
    simp [e_inner, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
    ring
  rw [← Fintype.sum_equiv e_outer.symm f g h_term]

/-- The zero function is in `ΣΠ'(G)` (take all output weights `β_j = 0`). -/
theorem zero_mem_sigmaPiClass (G : ℝ → ℝ) (r : ℕ) :
    (fun _ : Fin r → ℝ => (0 : ℝ)) ∈ sigmaPiClass G r := by
  refine ⟨1, fun _ => 0, fun _ => 1, fun _ _ => fun _ => 0, fun _ _ => 0, ?_⟩
  ext x; simp [sigmaPiNetworkAffine, sigmaPiNetwork]

/-- Any constant function is in `ΣΠ'(G)` when `G` is nonconstant. -/
theorem constant_mem_sigmaPiClass {G : ℝ → ℝ} (hGnonconst : ¬ ∀ a b, G a = G b)
    (c : ℝ) : (fun _ : Fin r → ℝ => c) ∈ sigmaPiClass G r := by
  rcases exists_ne_zero_of_nonconstant hGnonconst with ⟨d, hd⟩
  have hGd : (fun _ : Fin r → ℝ => G d) ∈ sigmaPiClass G r := by
    refine ⟨1, fun _ => 1, fun _ => 1, fun _ _ => fun _ => 0, fun _ _ => d, ?_⟩
    ext x; simp [sigmaPiNetworkAffine, sigmaPiNetwork, affineMap]
  have := sigmaPiClass_smul (c / G d) hGd
  -- (c / G d) • (fun _ => G d) = fun _ => c
  have h_eq : (c / G d) • (fun _ : Fin r → ℝ => G d) = (fun _ : Fin r → ℝ => c) := by
    ext x; simp [smul_eq_mul, div_mul_cancel₀ c hd]
  rw [h_eq] at this
  exact this

/-! ## The ΣΠ subalgebra of continuous functions -/

/-- The ΣΠ subalgebra: the subalgebra of `C(Fin r → ℝ, ℝ)` consisting of
continuous functions whose underlying function lies in `ΣΠ'(G)`. -/
def sigmaPiSubalgebra (G : ℝ → ℝ) (hGnonconst : ¬ ∀ a b, G a = G b) (r : ℕ) :
    Subalgebra ℝ C(Fin r → ℝ, ℝ) where
  carrier := {f : C(Fin r → ℝ, ℝ) | (f : (Fin r → ℝ) → ℝ) ∈ sigmaPiClass G r}
  add_mem' := by
    intro f g hf hg
    have hf' : (f : (Fin r → ℝ) → ℝ) ∈ sigmaPiClass G r := hf
    have hg' : (g : (Fin r → ℝ) → ℝ) ∈ sigmaPiClass G r := hg
    have h_add : ((f + g : C(Fin r → ℝ, ℝ)) : (Fin r → ℝ) → ℝ) ∈ sigmaPiClass G r := by
      simpa using sigmaPiClass_add hf' hg'
    exact h_add
  zero_mem' := by
    have h : ((0 : C(Fin r → ℝ, ℝ)) : (Fin r → ℝ) → ℝ) ∈ sigmaPiClass G r := by
      show (fun _ : Fin r → ℝ => (0 : ℝ)) ∈ sigmaPiClass G r
      exact zero_mem_sigmaPiClass G r
    exact h
  one_mem' := by
    have h : ((1 : C(Fin r → ℝ, ℝ)) : (Fin r → ℝ) → ℝ) ∈ sigmaPiClass G r := by
      show (fun _ : Fin r → ℝ => (1 : ℝ)) ∈ sigmaPiClass G r
      exact constant_mem_sigmaPiClass hGnonconst (1 : ℝ)
    exact h
  mul_mem' := by
    intro f g hf hg
    have hf' : (f : (Fin r → ℝ) → ℝ) ∈ sigmaPiClass G r := hf
    have hg' : (g : (Fin r → ℝ) → ℝ) ∈ sigmaPiClass G r := hg
    have h_mul : ((f * g : C(Fin r → ℝ, ℝ)) : (Fin r → ℝ) → ℝ) ∈ sigmaPiClass G r := by
      simpa using sigmaPiClass_mul hf' hg'
    exact h_mul
  algebraMap_mem' := by
    intro c
    have h : ((algebraMap ℝ C(Fin r → ℝ, ℝ) c : C(Fin r → ℝ, ℝ)) : (Fin r → ℝ) → ℝ) ∈ sigmaPiClass G r := by
      show (fun _ : Fin r → ℝ => c) ∈ sigmaPiClass G r
      exact constant_mem_sigmaPiClass hGnonconst c
    exact h

/-! ## The subalgebra separates points -/

/-- The ΣΠ subalgebra separates points: for any distinct `x`, `y` in `ℝ^r`,
there is a ΣΠ network taking different values at `x` and `y`. -/
theorem sigmaPiSubalgebra_separatesPoints (G : ℝ → ℝ) (hG : Continuous G)
    (hGnonconst : ¬ ∀ a b, G a = G b) (r : ℕ) :
    (sigmaPiSubalgebra G hGnonconst r).SeparatesPoints := by
  rcases exists_ne_of_nonconstant hGnonconst with ⟨a, b, hGne⟩
  intro x y hxy
  have h_exists_i : ∃ i : Fin r, x i ≠ y i := by
    contrapose! hxy
    ext i; exact hxy i
  rcases h_exists_i with ⟨i, hi⟩
  set d := x i - y i with hd
  have hd_ne : d ≠ 0 := by
    rw [hd, sub_ne_zero]
    exact hi
  set w_i := (a - b) / d with hw_i
  set c := a - w_i * x i with hc
  let w : Fin r → ℝ := fun j => if j = i then w_i else 0
  have h_sum_w_x : (∑ j : Fin r, w j * x j) = w_i * x i := by
    simp [w]
  have h_sum_w_y : (∑ j : Fin r, w j * y j) = w_i * y i := by
    simp [w]
  have hAx : affineMap w c x = a := by
    dsimp [affineMap]
    rw [h_sum_w_x, hc]
    ring
  have hAy : affineMap w c y = b := by
    dsimp [affineMap]
    rw [h_sum_w_y, hc, hw_i, hd]
    field_simp [hd_ne]
    ring
  let f : C(Fin r → ℝ, ℝ) :=
    ⟨fun z => G (affineMap w c z), hG.comp (continuous_affineMap w c)⟩
  have hf_mem : f ∈ sigmaPiSubalgebra G hGnonconst r := by
    have h_class : (f : (Fin r → ℝ) → ℝ) ∈ sigmaPiClass G r := by
      refine ⟨1, fun _ => 1, fun _ => 1, fun _ _ => w, fun _ _ => c, ?_⟩
      ext z
      simp [sigmaPiNetworkAffine, sigmaPiNetwork, f, affineMap]
    exact h_class
  refine ⟨(f : (Fin r → ℝ) → ℝ), ⟨f, hf_mem, rfl⟩, ?_⟩
  have hfx : (f : (Fin r → ℝ) → ℝ) x = G a := by
    change G (affineMap w c x) = G a
    rw [hAx]
  have hfy : (f : (Fin r → ℝ) → ℝ) y = G b := by
    change G (affineMap w c y) = G b
    rw [hAy]
  rw [hfx, hfy]
  exact hGne

/-! ## Theorem 2.1 -/

/-- **Theorem 2.1** (Hornik, Stinchcombe & White 1989).
Let `G` be any continuous nonconstant function from `ℝ` to `ℝ`.
Then `ΣΠ'(G)` is uniformly dense on compacta in `C'`. -/
theorem theorem_2_1 (G : ℝ → ℝ) (hG : Continuous G) (hGnonconst : ¬ ∀ a b, G a = G b) (r : ℕ) :
    UniformDenseOnCompacta (sigmaPiClass G r) (continuousClass r) := by
  intro K hK f hf ε hε
  have hf_cont : Continuous f := hf
  let fC : C(Fin r → ℝ, ℝ) := ⟨f, hf_cont⟩
  have h_sep : (sigmaPiSubalgebra G hGnonconst r).SeparatesPoints :=
    sigmaPiSubalgebra_separatesPoints G hG hGnonconst r
  obtain ⟨g, hg_mem, hg_approx⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      h_sep fC hK hε
  have hg_class : (g : (Fin r → ℝ) → ℝ) ∈ sigmaPiClass G r := by
    simpa [sigmaPiSubalgebra] using hg_mem
  refine ⟨(g : (Fin r → ℝ) → ℝ), hg_class, ?_⟩
  intro x hx
  have h := hg_approx x hx
  simpa [fC, Real.norm_eq_abs] using h

end HornikApproximation
