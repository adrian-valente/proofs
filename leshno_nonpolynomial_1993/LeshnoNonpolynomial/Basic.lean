module

public import Mathlib

/-!
# Leshno, Lin, Pinkus & Schocken (1993): basic definitions

This file formalizes the basic objects of

* Moshe Leshno, Vladimir Ya. Lin, Allan Pinkus, and Shimon Schocken,
  *Multilayer Feedforward Networks With a Nonpolynomial Activation Function
  Can Approximate Any Function*, Neural Networks 6 (1993), 861–867.

The paper characterizes the activation functions `σ` for which single-hidden-layer
feedforward networks are universal approximators: the span
`Σ_n(σ) = span {σ(w · x + θ) : w ∈ ℝ^n, θ ∈ ℝ}` is dense in `C(ℝ^n)`
(uniformly on compacta) if and only if `σ` is not a polynomial.

We represent vectors in `ℝ^n` as functions `Fin n → ℝ`, matching the other
formalizations in this repository.  The main definitions are:

* `affineMap` — an affine pre-activation `x ↦ w·x + θ` on `ℝ^n`;
* `networkFun` / `networkFun1` — a single hidden-unit generator
  `x ↦ σ(w·x + θ)` in `n` variables / in one variable;
* `networkSpan` / `networkSpan1` — the span `Σ_n(σ)` / `Σ₁(σ)` as a submodule
  of the function space;
* `ridgeClass` — the span of ridge functions `x ↦ g(a·x)` with continuous
  profile `g` (the class `V` used in Step 2 of the proof);
* `UniformDenseOnCompacta` / `UniformDenseOnCompacta1` — uniform density on
  all compact subsets (Definition 5 of the paper);
* `closureUC` — membership in the uniform-on-compacta closure of a set of
  univariate functions;
* `IsPolynomial` — the predicate "`σ` is (the evaluation of) an algebraic
  polynomial".
-/

@[expose] public section

namespace LeshnoNonpolynomial

open Filter Set Metric
open scoped Topology

variable {n : ℕ}

/-! ## Affine pre-activations and network generators -/

/-- An **affine pre-activation** `A(x) = w·x + θ` on `ℝ^n`, where `w` is a
weight vector and `θ` a threshold.  This is the argument of the activation
function at each hidden unit (equation (1) of the paper). -/
def affineMap (w : Fin n → ℝ) (θ : ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => (∑ i, w i * x i) + θ

/-- An affine map evaluates to the dot product plus threshold. -/
@[simp] theorem affineMap_apply (w : Fin n → ℝ) (θ : ℝ) (x : Fin n → ℝ) :
    affineMap w θ x = (∑ i, w i * x i) + θ := rfl

/-- An affine map is continuous. -/
theorem continuous_affineMap (w : Fin n → ℝ) (θ : ℝ) : Continuous (affineMap w θ) := by
  unfold affineMap
  fun_prop

/-- Scaling the weight vector scales the dot product:
`affineMap (c • w) θ x = c * affineMap w 0 x + θ`. -/
theorem affineMap_smul (c : ℝ) (w : Fin n → ℝ) (θ : ℝ) (x : Fin n → ℝ) :
    affineMap (c • w) θ x = c * affineMap w 0 x + θ := by
  simp only [affineMap_apply, Pi.smul_apply, smul_eq_mul, add_zero]
  rw [Finset.mul_sum]
  refine congrArg (· + θ) (Finset.sum_congr rfl fun i _ => ?_)
  ring

/-- A single **hidden-unit generator** `x ↦ σ(w·x + θ)` on `ℝ^n`. -/
def networkFun (σ : ℝ → ℝ) (w : Fin n → ℝ) (θ : ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => σ (affineMap w θ x)

/-- A single **hidden-unit generator** `x ↦ σ(w*x + θ)` on `ℝ`. -/
def networkFun1 (σ : ℝ → ℝ) (w θ : ℝ) : ℝ → ℝ :=
  fun x => σ (w * x + θ)

/-! ## The network spans `Σ_n(σ)` and `Σ₁(σ)` -/

/-- `Σ_n(σ)`, the span of all single-hidden-unit generators on `ℝ^n`:
`Σ_n(σ) = span {σ(w·x + θ) : w ∈ ℝ^n, θ ∈ ℝ}`.
This is the family of functions computed by single-hidden-layer networks
with activation `σ` (equation (1) and the definition of `Σ_n` in Theorem 1
of the paper). -/
def networkSpan (σ : ℝ → ℝ) : Submodule ℝ ((Fin n → ℝ) → ℝ) :=
  Submodule.span ℝ {f | ∃ (w : Fin n → ℝ) (θ : ℝ), f = networkFun σ w θ}

/-- `Σ₁(σ)`, the span of all single-hidden-unit generators on `ℝ`:
`Σ₁(σ) = span {σ(w*x + θ) : w, θ ∈ ℝ}`. -/
def networkSpan1 (σ : ℝ → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {f | ∃ (w θ : ℝ), f = networkFun1 σ w θ}

/-- A generator lies in the network span. -/
theorem networkFun_mem_networkSpan (σ : ℝ → ℝ) (w : Fin n → ℝ) (θ : ℝ) :
    networkFun σ w θ ∈ networkSpan σ :=
  Submodule.subset_span ⟨w, θ, rfl⟩

/-- A univariate generator lies in the univariate network span. -/
theorem networkFun1_mem_networkSpan1 (σ : ℝ → ℝ) (w θ : ℝ) :
    networkFun1 σ w θ ∈ networkSpan1 σ :=
  Submodule.subset_span ⟨w, θ, rfl⟩

/-! ## Ridge functions (the class `V` of Step 2) -/

/-- The class `V` of **ridge functions** on `ℝ^n`: the span of all functions
`x ↦ g(a·x)` with `a ∈ ℝ^n` and continuous profile `g : ℝ → ℝ`.
Step 2 of the paper's proof uses that `V` is dense in `C(ℝ^n)` (a result
cited from Vostrecov–Kreines (1961) and Lin–Pinkus); we take this density as
an explicit hypothesis `ridgeClass_dense` in `Reduction.lean`. -/
def ridgeClass : Submodule ℝ ((Fin n → ℝ) → ℝ) :=
  Submodule.span ℝ {f | ∃ (a : Fin n → ℝ) (g : ℝ → ℝ), Continuous g ∧
    f = fun x => g (affineMap a 0 x)}

/-! ## Function classes and density (Definition 5) -/

/-- The class `C(ℝ^n)` of continuous functions `(Fin n → ℝ) → ℝ`. -/
def continuousClass : Set ((Fin n → ℝ) → ℝ) := {f | Continuous f}

/-- The class `C(ℝ)` of continuous functions `ℝ → ℝ`. -/
def continuousClass1 : Set (ℝ → ℝ) := {f | Continuous f}

/-- A set `S` of functions on `ℝ^n` is **uniformly dense on compacta** in a set
`T` if for every compact `K ⊆ ℝ^n`, every `f ∈ T`, and every `ε > 0`, there
exists `g ∈ S` with `sup_{x ∈ K} |g(x) - f(x)| < ε`.

This is Definition 5 of the paper (specialized to `ε`-approximation rather
than sequences, which is equivalent in a metric setting). -/
def UniformDenseOnCompacta (S T : Set ((Fin n → ℝ) → ℝ)) : Prop :=
  ∀ (K : Set (Fin n → ℝ)), IsCompact K →
  ∀ f ∈ T, ∀ ε > 0,
    ∃ g ∈ S, ∀ x ∈ K, |g x - f x| < ε

/-- Uniform density on compacta for univariate functions `ℝ → ℝ`. -/
def UniformDenseOnCompacta1 (S T : Set (ℝ → ℝ)) : Prop :=
  ∀ (K : Set ℝ), IsCompact K →
  ∀ f ∈ T, ∀ ε > 0,
    ∃ g ∈ S, ∀ x ∈ K, |g x - f x| < ε

/-- If `S` is uniformly dense on compacta in `T'` and `T ⊆ T'`, then `S` is
uniformly dense on compacta in `T`. -/
theorem UniformDenseOnCompacta.mono_right {S T T' : Set ((Fin n → ℝ) → ℝ)}
    (h : UniformDenseOnCompacta S T') (hst : T ⊆ T') :
    UniformDenseOnCompacta S T := by
  intro K hK f hf ε hε
  exact h K hK f (hst hf) ε hε

/-- Univariate version of `UniformDenseOnCompacta.mono_right`. -/
theorem UniformDenseOnCompacta1.mono_right {S T T' : Set (ℝ → ℝ)}
    (h : UniformDenseOnCompacta1 S T') (hst : T ⊆ T') :
    UniformDenseOnCompacta1 S T := by
  intro K hK f hf ε hε
  exact h K hK f (hst hf) ε hε

/-! ## The uniform-on-compacta closure -/

/-- `closureUC S g` means that `g` lies in the closure of `S` with respect to
uniform convergence on compact subsets of `ℝ`: for every compact `K` and every
`ε > 0` there is `f ∈ S` with `sup_{x ∈ K} |f(x) - g(x)| < ε`.

The paper writes `Σ̅₁` for this closure; Steps 3–5 of the proof show that
various functions belong to `Σ̅₁`. -/
def closureUC (S : Submodule ℝ (ℝ → ℝ)) (g : ℝ → ℝ) : Prop :=
  ∀ (K : Set ℝ), IsCompact K → ∀ ε > 0, ∃ f ∈ S, ∀ x ∈ K, |f x - g x| < ε

/-- Density on compacta unravels to closure membership pointwise. -/
theorem uniformDenseOnCompacta1_iff (S : Submodule ℝ (ℝ → ℝ)) (T : Set (ℝ → ℝ)) :
    UniformDenseOnCompacta1 (S : Set (ℝ → ℝ)) T ↔ ∀ g ∈ T, closureUC S g := by
  constructor
  · intro h g hg K hK ε hε
    exact h K hK g hg ε hε
  · intro h K hK g hg ε hε
    exact h g hg K hK ε hε

/-! ## Polynomial activations -/

/-- `IsPolynomial σ` means that `σ` is (the evaluation of) an algebraic
polynomial: there is `p : ℝ[X]` with `σ x = p.eval x` for all `x`.
The main theorem of the paper states that `Σ_n(σ)` is dense in `C(ℝ^n)` if and
only if `¬ IsPolynomial σ` (for `σ` in the class `M` of locally bounded,
piecewise continuous functions). -/
def IsPolynomial (σ : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, ∀ x, σ x = p.eval x

end LeshnoNonpolynomial
