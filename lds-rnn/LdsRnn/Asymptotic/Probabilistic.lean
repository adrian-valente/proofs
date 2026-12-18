/-
Copyright (c) 2026. All rights reserved.
-/
import LdsRnn.Asymptotic.Whitening

/-!
# Probabilistic layer: i.i.d. ensembles and a.s. asymptotic Markovianity

This file connects the deterministic core of Appendix B (`KalmanGain.lean`) to the
probabilistic setting of the paper, where the observation matrix `C_t` is a random
`t × d` matrix with i.i.d. mean-zero, unit-variance entries.

* `entrywiseStrongLaw`: for an infinite random array `X i j` whose entries in each
  column form a pairwise independent, identically distributed integrable sequence
  (in particular, for the i.i.d. entries of a random observation matrix), the column
  averages converge almost surely to the common mean — the entrywise law of large
  numbers. Instantiated at mean zero, this is the LLN ingredient of Appendix B.
* `aeTendstoInvCtCDot` and `aeTendstoKalmanGainMulC`: the deterministic asymptotic
  statements lifted to almost-sure statements for random observation matrices, under
  an almost-sure coercivity hypothesis `μₙ(ω) → ∞` with
  `μₙ(ω) * v ⬝ᵥ v ≤ (Cₙ(ω) *ᵥ v) ⬝ (Cₙ(ω) *ᵥ v)`.

The coercivity hypothesis is a documented stand-in for the random-matrix lower bound
`λ_min(CᵀC) ≥ c n` holding a.s. for large `t` (cf. Wainwright, *High-Dimensional
Statistics*, Thm 6.1, used in the second proof of Appendix B); it is assumed here
rather than derived from the i.i.d. hypothesis, which would require a formal
development of random-matrix theory beyond the scope of this module.
-/

open Matrix Filter MeasureTheory
open scoped Topology

namespace LdsRnn.Asymptotic

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}

section StrongLaw

/-- **Entrywise strong law of large numbers for an i.i.d. ensemble.** For a random
array `X : ℕ → ℕ → ℝ` whose entries in each column `j` form a pairwise independent,
identically distributed, integrable sequence with common mean `m`, the column
averages `(1/n) ∑_{i<n} X i j` converge almost surely to `m`. Applied to a random
observation matrix with i.i.d. entries, this is the LLN ingredient of Appendix B. -/
theorem entrywiseStrongLaw {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (X : ℕ → ℕ → Ω → ℝ) {m : ℝ}
    (hint : ∀ j : ℕ, Integrable (X 0 j) μ)
    (hmean : ∀ j : ℕ, μ[X 0 j] = m)
    (hindep : ∀ j : ℕ, Pairwise (fun i i' => IndepFun (X i j) (X i' j) μ))
    (hident : ∀ (j i : ℕ), IdentDistrib (X i j) (X 0 j) μ μ) :
    ∀ j : ℕ, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X i j ω) / n) atTop
      (𝓝 m) := by
  intro j
  have h1 := strong_law_ae_real (fun i => X i j) (hint j)
    (hindep j) (hident j)
  rwa [hmean j] at h1

/-- Mean-zero version of `entrywiseStrongLaw`: the entrywise averages of an i.i.d.
zero-mean ensemble converge almost surely to zero. -/
theorem entrywiseStrongLaw_zero {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (X : ℕ → ℕ → Ω → ℝ)
    (hint : ∀ j : ℕ, Integrable (X 0 j) μ)
    (hmean : ∀ j : ℕ, μ[X 0 j] = 0)
    (hindep : ∀ j : ℕ, Pairwise (fun i i' => IndepFun (X i j) (X i' j) μ))
    (hident : ∀ (j : ℕ) (i : ℕ), IdentDistrib (X i j) (X 0 j) μ μ) :
    ∀ j : ℕ, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X i j ω) / n) atTop
      (𝓝 0) := by
  have h := entrywiseStrongLaw X (m := 0) hint hmean hindep hident
  exact h

end StrongLaw

section Asymptotic

variable {d : ℕ}

/-- **Appendix B, probabilistic asymptotics (error term).** For random observation
matrices `Cₙ(ω)` with an almost-surely coercive sequence of constants `μₙ(ω) → ∞`,
the quadratic form of `(1 + CₙᵀCₙ)⁻¹` vanishes almost surely. The coercivity
hypothesis is a documented stand-in for the random-matrix lower bound
`λ_min(CₙᵀCₙ) ≥ c n` (Wainwright, Thm 6.1). -/
theorem aeTendstoInvCtCDot {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (f : ℕ → ℕ) (C : ∀ n : ℕ, Ω → Matrix (Fin (f n)) (Fin d) ℝ)
    (μn : Ω → ℕ → ℝ)
    (hμ0 : ∀ᵐ ω ∂μ, ∀ n : ℕ, 0 ≤ μn ω n)
    (hcoerc : ∀ᵐ ω ∂μ, ∀ (n : ℕ) (v : Fin d → ℝ),
      μn ω n * (v ⬝ᵥ v) ≤ (C n ω *ᵥ v) ⬝ᵥ (C n ω *ᵥ v))
    (htop : ∀ᵐ ω ∂μ, Tendsto (μn ω) atTop atTop)
    (v : Fin d → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => dotProduct ((1 + (C n ω)ᵀ * C n ω)⁻¹ *ᵥ v) v) atTop (𝓝 0) := by
  refine ((hμ0.and hcoerc).and htop).mono fun ω hω => ?_
  exact tendsto_invCtC_dot f (fun n => C n ω) (fun n => hω.1.1 n)
    (fun n v => hω.1.2 n v) hω.2 v

/-- **Appendix B, probabilistic asymptotics: a.s. Markovianity.** Under the same
almost-sure coercivity hypothesis, the steady-state Kalman gain of the whitened
system satisfies `Kₙ Cₙ → I` in quadratic form, almost surely: the latent linear
dynamical system becomes asymptotically Markovian from the observations, a.s. -/
theorem aeTendstoKalmanGainMulC
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (f : ℕ → ℕ) (C : ∀ n : ℕ, Ω → Matrix (Fin (f n)) (Fin d) ℝ)
    (μn : Ω → ℕ → ℝ)
    (hμ0 : ∀ᵐ ω ∂μ, ∀ n : ℕ, 0 ≤ μn ω n)
    (hcoerc : ∀ᵐ ω ∂μ, ∀ (n : ℕ) (v : Fin d → ℝ),
      μn ω n * (v ⬝ᵥ v) ≤ (C n ω *ᵥ v) ⬝ᵥ (C n ω *ᵥ v))
    (htop : ∀ᵐ ω ∂μ, Tendsto (μn ω) atTop atTop)
    (v : Fin d → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => dotProduct
        ((kalmanGain (1 : Matrix (Fin d) (Fin d) ℝ) (C n ω)
          (1 : Matrix (Fin (f n)) (Fin (f n)) ℝ) * C n ω) *ᵥ v) v)
        atTop (𝓝 (v ⬝ᵥ v)) := by
  refine ((hμ0.and hcoerc).and htop).mono fun ω hω => ?_
  exact tendsto_kalmanGain_mulC_dot f (fun n => C n ω) (fun n => hω.1.1 n)
    (fun n v => hω.1.2 n v) hω.2 v

end Asymptotic

end LdsRnn.Asymptotic
