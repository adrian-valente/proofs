module

public import CybenkoApproximation.Basic
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Cybenko (1989), "Approximation by superpositions of a sigmoidal function": measure-theoretic infrastructure

This file formalizes the measure-theoretic ingredients of

* George Cybenko, *Approximation by Superpositions of a Sigmoidal Function*,
  Mathematics of Control, Signals, and Systems 2 (1989), 303–314.

Section 2 of the paper uses the Hahn–Banach theorem and the Riesz representation
theorem to reduce density to discriminativity: the only finite
signed Borel measure on the unit cube `I_n = [0,1]ⁿ` that annihilates all ridge
functions `x ↦ σ(yᵀx + θ)` is the zero measure.  Theorem 1 then deduces density
of finite network sums in `C(I_n)` from discriminativity via a dual-annihilator
argument.

We provide:

* `IsDiscriminatoryOnCube σ n` — the discriminativity predicate (Cybenko's
  Definition 2): an activation `σ` (not assumed continuous) is discriminatory
  on the unit cube if the only finite signed measure `μ` on `unitCube n`
  satisfying `∫ᵛ x, ridge σ y θ x.1 ∂<•μ = 0` for all weight vectors `y` and
  thresholds `θ` is `μ = 0`.  The integral uses the plain restricted ridge
  function `fun x : unitCube n => ridge σ y θ x.1`, with no continuity
  assumption on `σ`; this matches Cybenko's Lemma 1, which applies to bounded
  measurable (possibly discontinuous) sigmoidal activations.

* `integrable_restricted_ridge_of_bounded_measurable` — a bounded measurable
  activation yields an integrable restricted ridge function against any signed
  measure on the cube, needed for the Lemma 1 proof where `σ` is sigmoidal
  (hence bounded and measurable) but not assumed continuous.

* `SignedRieszRepresentation n` — the proposition that every continuous
  `ℝ`-linear functional `L : C(unitCube n, ℝ) →L[ℝ] ℝ` is represented by
  integration against a finite signed Borel measure on the cube.

* `dual_annihilator_of_signedRiesz_and_discriminatory` — the bridge theorem:
  signed Riesz representation plus discriminativity (and continuity of `σ`,
  needed to connect to `networkSubmoduleOnCube`) implies that the only
  continuous linear functional annihilating the network submodule
  `networkSubmoduleOnCube σ n hσ` is zero.  This is exactly the dual-annihilator
  hypothesis needed for the Hahn–Banach density argument in `Density.lean`.

* Partial results toward proving `SignedRieszRepresentation` from Mathlib's
  positive Riesz–Markov–Kakutani theorem (`RealRMK`): the integral against a
  signed measure decomposes as the difference of integrals against its Jordan
  positive and negative parts (`integral_signedMeasure_eq_sub_jordan`), and
  every *positive* continuous linear functional on `C(K, ℝ)` for a compact space
  `K` is represented by a positive finite regular measure
  (`positiveCLM_exists_measure`).  The remaining gap — decomposing an arbitrary
  continuous linear functional into a difference of positive ones (the
  Riesz–Kantorovich / Jordan decomposition of the dual of `C(K)`) — is not yet
  available in Mathlib; see `signedRieszRepresentation_of_positive_decomposition`
  for the precise reduction.
-/

@[expose] public section

namespace CybenkoApproximation

open MeasureTheory
open scoped CompactlySupported ENNReal NNReal

variable {n : ℕ}

/-! ## Integrability of functions against signed measures on the cube -/

section integrability

variable {X : Type*} [MeasurableSpace X]

/-- The variation of a signed measure is a finite measure (via the Jordan
decomposition: `totalVariation` is finite and equals `variation`). -/
lemma isFiniteMeasure_variation (μ : SignedMeasure X) : IsFiniteMeasure μ.variation := by
  rw [← SignedMeasure.totalVariation_eq_variation μ]
  infer_instance

end integrability

section integrabilityTop

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A continuous real-valued function on a compact space is integrable with
respect to any signed measure (its variation is a finite measure, and a
continuous function on a compact space has compact support). -/
lemma integrable_continuous_of_compactSpace (μ : SignedMeasure X) (f : C(X, ℝ)) :
    μ.Integrable (f : X → ℝ) := by
  have hfin : IsFiniteMeasure μ.variation := isFiniteMeasure_variation μ
  haveI : IsFiniteMeasure μ.variation := hfin
  have h_cont : Continuous (f : X → ℝ) := f.continuous
  have h_compact_support : HasCompactSupport (f : X → ℝ) :=
    HasCompactSupport.of_compactSpace (f : X → ℝ)
  exact h_cont.integrable_of_hasCompactSupport h_compact_support

/-- The integral of a continuous function against a signed measure on a compact
space equals the difference of the integrals against the positive and negative
parts of its Jordan decomposition. -/
lemma integral_signedMeasure_eq_sub_jordan (μ : SignedMeasure X) (f : C(X, ℝ)) :
    ∫ᵛ x, f x ∂<•μ =
      (∫ x, f x ∂(μ.toJordanDecomposition.posPart)) -
      (∫ x, f x ∂(μ.toJordanDecomposition.negPart)) := by
  set pos := μ.toJordanDecomposition.posPart.toSignedMeasure with hpos
  set neg := μ.toJordanDecomposition.negPart.toSignedMeasure with hneg
  have h_jordan : μ = pos - neg := by
    calc
      μ = μ.toJordanDecomposition.toSignedMeasure := by
        rw [SignedMeasure.toSignedMeasure_toJordanDecomposition]
      _ = pos - neg := rfl
  have h_pos_int : pos.Integrable (f : X → ℝ) :=
    integrable_continuous_of_compactSpace _ f
  have h_neg_int : neg.Integrable (f : X → ℝ) :=
    integrable_continuous_of_compactSpace _ f
  calc
    ∫ᵛ x, f x ∂<•μ = ∫ᵛ x, f x ∂<•(pos - neg) := by rw [h_jordan]
    _ = (∫ᵛ x, f x ∂<•pos) - (∫ᵛ x, f x ∂<•neg) := by
      apply VectorMeasure.integral_sub_vectorMeasure h_pos_int h_neg_int
    _ = (∫ x, f x ∂(μ.toJordanDecomposition.posPart)) -
        (∫ x, f x ∂(μ.toJordanDecomposition.negPart)) := by
      simp [pos, neg, VectorMeasure.integral_toSignedMeasure]

end integrabilityTop

/-! ## Integrability of bounded measurable restricted ridges -/

section boundedMeasurableRidge

variable {n : ℕ}

/-- If the activation `σ` is measurable and bounded, then for any weight vector
`y` and threshold `θ`, the restricted ridge function
`fun x : unitCube n => ridge σ y θ x.1` is integrable with respect to any
signed measure `μ` on the unit cube.

This is the integrability lemma needed for Cybenko's Lemma 1, where `σ` is
sigmoidal (hence bounded and measurable) but not assumed continuous.  The proof
uses that `μ.variation` is a finite measure and that a bounded measurable
function is integrable against a finite measure. -/
lemma integrable_restricted_ridge_of_bounded_measurable
    (σ : ℝ → ℝ) (hσ_meas : Measurable σ)
    (hσ_bounded : ∃ C : ℝ, ∀ x : ℝ, |σ x| ≤ C)
    (y : Fin n → ℝ) (θ : ℝ) (μ : SignedMeasure (unitCube n)) :
    μ.Integrable (fun x : unitCube n => ridge σ y θ x.1) := by
  rcases hσ_bounded with ⟨C, hC⟩
  have hfin : IsFiniteMeasure μ.variation := isFiniteMeasure_variation μ
  haveI : IsFiniteMeasure μ.variation := hfin
  -- The affine map x ↦ ∑ i, y i * x i + θ is continuous, hence measurable
  have h_affine_meas : Measurable (fun x : Fin n → ℝ => ∑ i, y i * x i + θ) := by
    fun_prop
  -- ridge σ y θ is measurable as a composition
  have h_ridge_meas : Measurable (ridge σ y θ) :=
    hσ_meas.comp h_affine_meas
  -- The restriction to the subtype is measurable
  have h_restrict_meas : Measurable (fun x : unitCube n => ridge σ y θ x.1) :=
    h_ridge_meas.comp measurable_subtypeVal
  -- It is also bounded by C
  have h_bound : ∀ x : unitCube n, ‖ridge σ y θ x.1‖ ≤ C := by
    intro x
    rw [Real.norm_eq_abs]
    exact hC _
  -- Now apply Integrable.of_bound; the bound holds for all x, hence almost everywhere
  refine MeasureTheory.Integrable.of_bound (h_restrict_meas.aestronglyMeasurable) C ?_
  exact ae_of_all μ.variation h_bound

end boundedMeasurableRidge

/-! ## Discriminativity on the unit cube -/

section discriminativity

/-- A (not necessarily continuous) activation `σ` is **discriminatory** on the
unit cube `K = [0,1]ⁿ` (Cybenko's Definition 2) if the only finite signed Borel
measure `μ` on `K` that annihilates every ridge function
`x ↦ σ(yᵀx + θ)` restricted to `K` is the zero measure.

Formally: for all `μ : SignedMeasure (unitCube n)`, if
`∫ᵛ x, ridge σ y θ x.1 ∂<•μ = 0` for all `y : Fin n → ℝ` and `θ : ℝ`,
then `μ = 0`.

Note that no continuity assumption on `σ` is required: the integral is defined
for any function (it is zero if the function is not integrable), and the
predicate is meaningful for bounded measurable sigmoidal activations as in
Cybenko's Lemma 1.  The lemma
`integrable_restricted_ridge_of_bounded_measurable` provides the integrability
needed to reason about these integrals when `σ` is bounded and measurable. -/
def IsDiscriminatoryOnCube (σ : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ (μ : SignedMeasure (unitCube n)),
    (∀ (y : Fin n → ℝ) (θ : ℝ), ∫ᵛ x, ridge σ y θ x.1 ∂<•μ = 0) → μ = 0

end discriminativity

/-! ## Signed Riesz representation -/

section signedRiesz

/-- The **signed Riesz representation** proposition for the unit cube:
every continuous `ℝ`-linear functional `L : C(unitCube n, ℝ) →L[ℝ] ℝ` on the
space of continuous functions on the compact cube `K = unitCube n` is
represented by integration against a finite signed Borel measure `μ` on `K`:

`L f = ∫ᵛ x, f x ∂<•μ`  for all `f ∈ C(K, ℝ)`.

This is the signed-measure version of the Riesz–Markov–Kakutani representation
theorem.  Mathlib provides the positive version
(`RealRMK.integral_rieszMeasure`) for positive linear functionals on
`C_c(X, ℝ)`; the signed version requires additionally decomposing an arbitrary
continuous linear functional into a difference of positive ones (the
Riesz–Kantorovich theorem for the dual of `C(K)`), which is not yet in Mathlib.
See `signedRieszRepresentation_of_positive_decomposition` below for the
precise reduction. -/
def SignedRieszRepresentation (n : ℕ) : Prop :=
  ∀ (L : C(unitCube n, ℝ) →L[ℝ] ℝ),
    ∃ (μ : SignedMeasure (unitCube n)),
      ∀ (f : C(unitCube n, ℝ)), L f = ∫ᵛ x, f x ∂<•μ

end signedRiesz

/-! ## Bridge: signed Riesz + discriminativity ⇒ dual annihilator -/

section bridge

/-- **Bridge theorem**: if signed Riesz representation holds for the unit cube
and the activation `σ` is discriminatory on the cube, then for any continuous
activation `σ` (with continuity hypothesis `hσ`), the only continuous linear
functional `L : C(unitCube n, ℝ) →L[ℝ] ℝ` that annihilates the network
submodule `networkSubmoduleOnCube σ n hσ` is the zero functional.

The continuity hypothesis `hσ` is needed only to connect the plain restricted
ridges (used in `IsDiscriminatoryOnCube`) to the continuous ridge maps
`ridgeOnCube hσ` that generate `networkSubmoduleOnCube σ n hσ`: when `σ` is
continuous, `ridgeOnCube hσ y θ x = ridge σ y θ x.1` by `ridgeOnCube_apply`.

This is exactly the dual-annihilator hypothesis needed for the Hahn–Banach
argument that deduces density of `networkSubmoduleOnCube σ n hσ` in
`C(unitCube n, ℝ)` (Cybenko's Theorem 1) from discriminativity. -/
theorem dual_annihilator_of_signedRiesz_and_discriminatory
    (σ : ℝ → ℝ) (hσ : Continuous σ) (n : ℕ)
    (hRiesz : SignedRieszRepresentation n)
    (hDisc : IsDiscriminatoryOnCube σ n)
    (L : C(unitCube n, ℝ) →L[ℝ] ℝ)
    (hL : ∀ f ∈ networkSubmoduleOnCube σ n hσ, L f = 0) : L = 0 := by
  -- Obtain the signed measure representing L
  obtain ⟨μ, hμ⟩ := hRiesz L
  -- μ annihilates all plain restricted ridge functions
  have hμ_ridge : ∀ (y : Fin n → ℝ) (θ : ℝ), ∫ᵛ x, ridge σ y θ x.1 ∂<•μ = 0 := by
    intro y θ
    -- L annihilates ridgeOnCube, and ridgeOnCube agrees with the plain ridge
    have hL_ridge : L (ridgeOnCube hσ y θ) = 0 :=
      hL (ridgeOnCube hσ y θ) (ridgeOnCube_mem_networkSubmoduleOnCube σ hσ y θ)
    rw [hμ (ridgeOnCube hσ y θ)] at hL_ridge
    -- Now hL_ridge : ∫ᵛ x, ridgeOnCube hσ y θ x ∂<•μ = 0
    -- But ridgeOnCube hσ y θ x = ridge σ y θ x.1 by ridgeOnCube_apply
    simpa [ridgeOnCube_apply] using hL_ridge
  -- By discriminativity, μ = 0
  have hμ_zero : μ = 0 := hDisc μ hμ_ridge
  -- Therefore L = 0
  ext f
  rw [hμ f, hμ_zero]
  simp

end bridge

/-! ## Partial results toward signed Riesz representation -/

section towardRiesz

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

/-- Every **positive** continuous linear functional `L` on `C(X, ℝ)` for a
compact T2 space `X` (i.e., `L f ≥ 0` whenever `f ≥ 0`) is represented by
integration against a positive finite regular Borel measure.

This is the positive part of the signed Riesz representation, obtained from
Mathlib's `RealRMK` theorem by using the equivalence between `C(X, ℝ)` and
`C_c(X, ℝ)` on a compact space. -/
theorem positiveCLM_exists_measure (L : C(X, ℝ) →L[ℝ] ℝ)
    (hL_pos : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ L f) :
    ∃ (μ : Measure X), IsFiniteMeasure μ ∧ μ.Regular ∧
      ∀ f : C(X, ℝ), L f = ∫ x, f x ∂μ := by
  -- Convert L to a positive linear functional on C_c(X, ℝ).
  -- On a compact space, every continuous function has compact support,
  -- so C(X, ℝ) and C_c(X, ℝ) are equivalent.
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g => L g.toContinuousMap
      map_add' := by
        intro g h
        exact map_add L g.toContinuousMap h.toContinuousMap
      map_smul' := by
        intro c g
        exact map_smul L c g.toContinuousMap
      monotone' := by
        intro g h hgh
        show L g.toContinuousMap ≤ L h.toContinuousMap
        have h_nonneg : 0 ≤ h.toContinuousMap - g.toContinuousMap := by
          intro x
          have hx := hgh x
          simp at hx ⊢
          linarith
        have hpos := hL_pos (h.toContinuousMap - g.toContinuousMap) h_nonneg
        linarith [map_sub L h.toContinuousMap g.toContinuousMap] }
  -- Apply RealRMK to get the representing measure
  let μ := RealRMK.rieszMeasure Λ
  have hμ_fin : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hμ_reg : μ.Regular := by
    dsimp [μ]
    infer_instance
  refine ⟨μ, hμ_fin, hμ_reg, ?_⟩
  intro f
  -- Convert f to C_c and use the RealRMK representation
  let f_c : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace f⟩
  calc
    L f = Λ f_c := rfl
    _ = ∫ x, f_c x ∂μ := by rw [RealRMK.integral_rieszMeasure]
    _ = ∫ x, f x ∂μ := rfl

/-- **Reduction of signed Riesz representation to positive decomposition.**
If every continuous linear functional `L : C(X, ℝ) →L[ℝ] ℝ` on a compact T2
space `X` can be decomposed as `L = L₁ - L₂` where `L₁, L₂` are positive
continuous linear functionals, then signed Riesz representation holds for `X`.

The missing ingredient — the existence of such a decomposition (the
Riesz–Kantorovich theorem / Jordan decomposition of the dual of `C(X)`) — is
not yet available in Mathlib.  Proving it would require developing the theory
of order-bounded linear functionals on vector lattices, which is a substantial
undertaking (typically 1000+ lines of code). -/
theorem signedRieszRepresentation_of_positive_decomposition
    (h_decomp : ∀ (L : C(X, ℝ) →L[ℝ] ℝ),
      ∃ (L₁ L₂ : C(X, ℝ) →L[ℝ] ℝ),
        (∀ f, 0 ≤ f → 0 ≤ L₁ f) ∧ (∀ f, 0 ≤ f → 0 ≤ L₂ f) ∧
        ∀ f, L f = L₁ f - L₂ f) :
    ∀ (L : C(X, ℝ) →L[ℝ] ℝ),
      ∃ (μ : SignedMeasure X), ∀ f : C(X, ℝ), L f = ∫ᵛ x, f x ∂<•μ := by
  intro L
  obtain ⟨L₁, L₂, hL₁_pos, hL₂_pos, hL_eq⟩ := h_decomp L
  obtain ⟨μ₁, hμ₁_fin, hμ₁_reg, hμ₁⟩ := positiveCLM_exists_measure L₁ hL₁_pos
  obtain ⟨μ₂, hμ₂_fin, hμ₂_reg, hμ₂⟩ := positiveCLM_exists_measure L₂ hL₂_pos
  haveI : IsFiniteMeasure μ₁ := hμ₁_fin
  haveI : IsFiniteMeasure μ₂ := hμ₂_fin
  -- The signed measure μ₁.toSignedMeasure - μ₂.toSignedMeasure represents L
  refine ⟨μ₁.toSignedMeasure - μ₂.toSignedMeasure, ?_⟩
  intro f
  rw [hL_eq f, hμ₁ f, hμ₂ f]
  have h_int₁ : (μ₁.toSignedMeasure).Integrable (f : X → ℝ) :=
    integrable_continuous_of_compactSpace _ f
  have h_int₂ : (μ₂.toSignedMeasure).Integrable (f : X → ℝ) :=
    integrable_continuous_of_compactSpace _ f
  rw [VectorMeasure.integral_sub_vectorMeasure h_int₁ h_int₂]
  simp [VectorMeasure.integral_toSignedMeasure]

end towardRiesz

end CybenkoApproximation
