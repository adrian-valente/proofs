# Formalizing "Multilayer Feedforward Networks With a Nonpolynomial Activation Function Can Approximate Any Function" in Lean

A Lean 4 + Mathlib formalization of the core results of
*Multilayer Feedforward Networks With a Nonpolynomial Activation Function Can
Approximate Any Function* (Leshno, Lin, Pinkus & Schocken, *Neural Networks*
6(6), 1993, pp. 861–867) — paper:
[DOI 10.1016/S0893-6080(05)80131-5](https://doi.org/10.1016/S0893-6080(05)80131-5).

The paper proves that a standard single-hidden-layer feedforward network with
activation `σ` can approximate any continuous function uniformly on compacta
**if and only if `σ` is not a polynomial** (for `σ` locally bounded and
piecewise continuous), generalizing the earlier sufficiency results of Cybenko
and Hornik–Stinchcombe–White (see the sibling projects in this repository).

## Scope

The full proof of Theorem 1 for the paper's general class `M` of activations
requires Steps 4–7 (convolution with mollifiers, Baire category on the Fréchet
space `C₀^∞`, and distribution theory).  This formalization covers:

* **Step 1 (necessity), completely** — for any `n ≥ 1`: if `σ` is a polynomial,
  then `Σ_n(σ)` is not dense in `C(ℝ^n)` (`Necessity.step1_not_dense`).
* **Step 3 (sufficiency for smooth activations), completely** — if `σ` is
  `C^∞` and not a polynomial, then `Σ₁(σ)` is dense in `C(ℝ)`
  (`Smooth.step3_smooth_dense`), including the calculus fact that a smooth
  function with a vanishing iterated derivative is a polynomial
  (`Smooth.exists_polynomial_of_iteratedDeriv_succ_eq_zero`).
* **Step 2 (reduction from `ℝ^n` to `ℝ`), completely** — density of `Σ₁(σ)` in
  `C(ℝ)` implies density of `Σ_n(σ)` in `C(ℝ^n)`, *assuming* the density of the
  ridge-function class `V` (an external result the paper cites from
  Vostrecov–Kreines (1961) and Lin–Pinkus), taken as the explicit hypothesis
  `hridge` (`Reduction.step2_reduction`).
* **Step 4 for continuous `σ`, completely** — the convolution
  `x ↦ ∫_{-α}^{α} σ(x-y) φ(y) dy` lies in the closure of `Σ₁(σ)`, proved by the
  paper's Riemann-sum argument with uniform continuity on compact sets
  (`Convolution.step4_convolution_continuous`).  The general case `σ ∈ M` with
  the small-measure exceptional set `U` is future work.
* **The threshold counterexample of Section 5, completely** — without the
  threshold parameter, `span {sin(w·x)}` consists of odd functions and cannot
  approximate `cos` (`Threshold.threshold_counterexample_sin`).
* **ReLU, unconditionally in one dimension** — `ReLU.lean` proves
  `step_relu_dense`: `Σ₁(relu)` is dense in `C(ℝ)` with *no* extra hypotheses,
  by a direct construction that bypasses mollification entirely: affine
  functions lie in `Σ₁(relu)` (`x = relu(x) − relu(−x)`, constants via zero
  weights), the piecewise-linear interpolant through nodes `(tⱼ, vⱼ)` has the
  exact ReLU-basis representation `v₀ + s₀(x−t₀) + Σᵢ (sᵢ−sᵢ₋₁)·relu(x−tᵢ)`
  (`plInterp_mem_networkSpan1_relu`), and uniform continuity makes fine
  interpolants `ε`-close to any continuous `g`.  Also `not_isPolynomial_relu`
  and `theorem_relu_multivariate` (ℝⁿ version via Step 2, conditional on
  `hridge` as before).

Assembled main results (`Theorems.lean`):

* `theorem1_sufficient_smooth` — smooth nonpolynomial `σ` + ridge density
  hypothesis ⇒ `Σ_n(σ)` dense in `C(ℝ^n)`;
* `theorem1_iff_smooth` — for `n ≥ 1` and smooth `σ`, the full if-and-only-if
  characterization of Theorem 1 (under the ridge density hypothesis).

Not formalized (future work): Steps 5–7 (Baire category on `C₀^∞` and the
distribution-theoretic conclusion that `σ` is a polynomial a.e.), Step 4 for
discontinuous `σ ∈ M`, and Propositions 1–3 (L^p(μ) density and restricted
weight sets).

## Files

* `LeshnoNonpolynomial/Basic.lean` — affine pre-activations, the network spans
  `Σ_n(σ)` / `Σ₁(σ)` as submodules, the ridge class `V`, uniform density on
  compacta (Definition 5 of the paper), the uniform-on-compacta closure
  `closureUC` (the paper's `Σ̅₁`), and the `IsPolynomial` predicate.
* `LeshnoNonpolynomial/Util.lean` — compactness helpers (absolute-value bounds
  on compact sets).
* `LeshnoNonpolynomial/Necessity.lean` — **Step 1**.  The univariate core
  (`exists_eps_not_approx_poly`) shows polynomials of degree `≤ k` cannot
  uniformly approximate `x^(k+1)` on `[0,1]`: they form a finite-dimensional
  (hence closed) subspace of `C([0,1])`, so approximability would force the
  polynomial identity `q = X^(k+1)` on the infinite set `[0,1]`.  The
  multivariate statement restricts network functions to a coordinate line.
* `LeshnoNonpolynomial/Smooth.lean` — **Step 3**.  Difference quotients in the
  weight `w` (via the mean value theorem and uniform continuity on compact
  sets) put every `x ↦ x^k · σ^(k)(w·x + θ)` in the closure of `Σ₁(σ)`
  (`closureUC_iteratedDeriv_monomial`); non-polynomiality gives a point where
  each `σ^(k)` is nonzero, so all monomials, hence all polynomials, lie in the
  closure; Weierstrass' theorem
  (`exists_polynomial_near_of_continuousOn`) finishes.
* `LeshnoNonpolynomial/Reduction.lean` — **Step 2**.  Lifting lemma
  (`lift_mem_networkSpan`: `f ∈ Σ₁(σ)` lifts to `x ↦ f(a·x) ∈ Σ_n(σ)`) and the
  reduction theorem with the ridge-density hypothesis.
* `LeshnoNonpolynomial/Convolution.lean` — **Step 4** (continuous case):
  right-endpoint Riemann sums on the uniform partition of `[-α, α]`, with the
  error bounded via uniform continuity of `σ` and `φ` on compact sets.
* `LeshnoNonpolynomial/Threshold.lean` — the Section 5 counterexample:
  threshold-free `sin` networks are odd, hence not universal.
* `LeshnoNonpolynomial/ReLU.lean` — ReLU universal approximation in `C(ℝ)`,
  unconditional, via the exact piecewise-linear representation in the ReLU
  basis; plus `theorem_relu_multivariate` (ℝⁿ, conditional on `hridge`).
* `LeshnoNonpolynomial/Theorems.lean` — assembled main results.

## Building

```bash
lake build
```

Requires the Lean toolchain pinned in `lean-toolchain` (same as the sibling
projects in this repository).
