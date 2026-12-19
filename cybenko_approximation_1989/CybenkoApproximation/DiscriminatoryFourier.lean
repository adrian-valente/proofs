module

public import CybenkoApproximation.Measure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Cybenko (1989), Lemma 1 (measure-theoretic half): discriminativity via Fourier uniqueness

This file proves the measure-theoretic second half of Cybenko's Lemma 1 independently of
sigmoids: if a finite signed Borel measure `μ` on the unit cube `I_n = [0,1]ⁿ` vanishes on all
open halfspaces `{x | 0 < yᵀx + θ}` and all hyperplanes `{x | yᵀx + θ = 0}`, then `μ = 0`.

The proof strategy (following Cybenko's own argument):

1. **Jordan decomposition**: write `μ = μ⁺ - μ⁻` with `μ⁺`, `μ⁻` finite positive measures.
2. **Pushforward equality on `ℝ`**: for each weight vector `y`, push `μ⁺` and `μ⁻` forward
   along the linear functional `x ↦ ∑ i, y i * x i`.  The hypotheses imply the two pushforward
   measures agree on all intervals `Ici t` (decomposing `Ici t` into a strict halfspace and a
   hyperplane), hence are equal by `Measure.ext_of_Ici`.
3. **Fourier uniqueness**: map `μ⁺` and `μ⁻` to the ambient space `EuclideanSpace ℝ (Fin n)`
   via the canonical embedding.  Using `charFun_map_eq_charFun_map_inner_one`, the equality of
   all one-dimensional pushforwards implies the characteristic functions agree, so
   `Measure.ext_of_charFun` gives equality of the mapped measures.
4. **Pull back**: the embedding is a measurable embedding, so `Measure.map` is injective and
   `μ⁺ = μ⁻` on the cube.  Hence `μ = μ⁺ - μ⁻ = 0`.
-/

@[expose] public section

namespace CybenkoApproximation

open MeasureTheory
open Set

variable {n : ℕ}

/-! ## Auxiliary definitions and lemmas -/

/-- The canonical continuous linear equivalence from `Fin n → ℝ` to `EuclideanSpace ℝ (Fin n)`
(the type with the `L²` inner product structure used for Fourier analysis). -/
noncomputable def toEuclidean : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm

/-- The linear functional on the unit cube associated to a weight vector `y`:
`x ↦ ∑ i, y i * x.1 i`. -/
def cubeLinearFunc (y : Fin n → ℝ) : unitCube n → ℝ :=
  fun x => ∑ i, y i * x.1 i

lemma continuous_cubeLinearFunc (y : Fin n → ℝ) : Continuous (cubeLinearFunc y) := by
  unfold cubeLinearFunc
  have : (fun x : unitCube n => ∑ i, y i * x.1 i) =
      (fun x : Fin n → ℝ => ∑ i, y i * x i) ∘ Subtype.val := rfl
  rw [this]
  refine Continuous.comp ?_ continuous_subtypeVal
  fun_prop

lemma measurable_cubeLinearFunc (y : Fin n → ℝ) : Measurable (cubeLinearFunc y) :=
  (continuous_cubeLinearFunc y).measurable

/-- The open halfspace `{x | 0 < ∑ i, y i * x.1 i + θ}` is measurable. -/
lemma measurableSet_fourier_halfspace (y : Fin n → ℝ) (θ : ℝ) :
    MeasurableSet {x : unitCube n | 0 < ∑ i, y i * x.1 i + θ} := by
  have h_cont : Continuous (fun x : unitCube n => ∑ i, y i * x.1 i + θ) := by
    have : (fun x : unitCube n => ∑ i, y i * x.1 i + θ) =
        (fun x : Fin n → ℝ => ∑ i, y i * x i + θ) ∘ Subtype.val := rfl
    rw [this]
    refine Continuous.comp ?_ continuous_subtypeVal
    fun_prop
  have h_eq : {x : unitCube n | 0 < ∑ i, y i * x.1 i + θ} =
      (fun x : unitCube n => ∑ i, y i * x.1 i + θ) ⁻¹' Ioi 0 := by
    ext x; simp
  rw [h_eq]
  exact h_cont.measurable measurableSet_Ioi

/-- The hyperplane `{x | ∑ i, y i * x.1 i + θ = 0}` is measurable. -/
lemma measurableSet_fourier_hyperplane (y : Fin n → ℝ) (θ : ℝ) :
    MeasurableSet {x : unitCube n | ∑ i, y i * x.1 i + θ = 0} := by
  have h_cont : Continuous (fun x : unitCube n => ∑ i, y i * x.1 i + θ) := by
    have : (fun x : unitCube n => ∑ i, y i * x.1 i + θ) =
        (fun x : Fin n → ℝ => ∑ i, y i * x i + θ) ∘ Subtype.val := rfl
    rw [this]
    refine Continuous.comp ?_ continuous_subtypeVal
    fun_prop
  have h_eq : {x : unitCube n | ∑ i, y i * x.1 i + θ = 0} =
      (fun x : unitCube n => ∑ i, y i * x.1 i + θ) ⁻¹' {0} := by
    ext x; simp
  rw [h_eq]
  exact h_cont.measurable (measurableSet_singleton 0)

/-! ## Jordan decomposition helpers -/

/-- For a measurable set `s`, the signed measure `μ s` equals the difference of the
`measureReal` of its positive and negative Jordan parts. -/
lemma signedMeasure_apply_eq_sub_measureReal (μ : SignedMeasure (unitCube n))
    (s : Set (unitCube n)) (hs : MeasurableSet s) :
    μ s = μ.toJordanDecomposition.posPart.real s - μ.toJordanDecomposition.negPart.real s := by
  have h := SignedMeasure.toSignedMeasure_toJordanDecomposition μ
  calc
    μ s = (μ.toJordanDecomposition.toSignedMeasure) s := by rw [h]
    _ = (μ.toJordanDecomposition.posPart.toSignedMeasure -
         μ.toJordanDecomposition.negPart.toSignedMeasure) s := rfl
    _ = μ.toJordanDecomposition.posPart.real s - μ.toJordanDecomposition.negPart.real s := by
      rw [Measure.toSignedMeasure_sub_apply hs]

/-- If two finite measures have equal `measureReal` on a set, they have equal measure on
that set (since `ENNReal.toReal` is injective on finite values). -/
lemma measure_eq_of_measureReal_eq {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set α} (h : μ.real s = ν.real s) : μ s = ν s := by
  rw [measureReal_def, measureReal_def] at h
  have hμ : μ s ≠ ⊤ := measure_ne_top μ s
  have hν : ν s ≠ ⊤ := measure_ne_top ν s
  rw [ENNReal.toReal_eq_toReal_iff] at h
  rcases h with (h | ⟨hμ0, hνtop⟩ | ⟨hμtop, hν0⟩)
  · exact h
  · exfalso; exact hν hνtop
  · exfalso; exact hμ hμtop

/-- If a signed measure vanishes on a measurable set `s`, then its positive and negative
Jordan parts agree on `s`. -/
lemma posPart_eq_negPart_of_signedMeasure_eq_zero (μ : SignedMeasure (unitCube n))
    (s : Set (unitCube n)) (hs : MeasurableSet s) (hμ : μ s = 0) :
    μ.toJordanDecomposition.posPart s = μ.toJordanDecomposition.negPart s := by
  have h := signedMeasure_apply_eq_sub_measureReal μ s hs
  rw [hμ] at h
  have hreal : μ.toJordanDecomposition.posPart.real s = μ.toJordanDecomposition.negPart.real s := by
    linarith
  exact measure_eq_of_measureReal_eq hreal

/-! ## Set decomposition: `Ici` preimage as disjoint union of halfspace and hyperplane -/

/-- The preimage of `Ici t` under `cubeLinearFunc y` decomposes as the disjoint union of the
open halfspace `{x | 0 < ∑ i, y i * x.1 i + (-t)}` and the hyperplane
`{x | ∑ i, y i * x.1 i + (-t) = 0}`. -/
lemma ici_preimage_eq_union (y : Fin n → ℝ) (t : ℝ) :
    (cubeLinearFunc y) ⁻¹' (Ici t) =
    {x : unitCube n | 0 < ∑ i, y i * x.1 i + (-t)} ∪
    {x : unitCube n | ∑ i, y i * x.1 i + (-t) = 0} := by
  ext x
  simp only [cubeLinearFunc, mem_preimage, mem_Ici, mem_union, mem_ofPred_eq]
  constructor
  · intro hle
    by_cases heq : ∑ i, y i * x.1 i + (-t) = 0
    · exact Or.inr heq
    · have hpos : 0 < ∑ i, y i * x.1 i + (-t) := by
        by_contra! hle2
        have heq' : ∑ i, y i * x.1 i + (-t) = 0 := by linarith
        exact heq heq'
      exact Or.inl hpos
  · intro h
    rcases h with (h | h)
    · linarith
    · linarith

/-- The open halfspace and the hyperplane in the decomposition are disjoint. -/
lemma disjoint_halfspace_hyperplane (y : Fin n → ℝ) (t : ℝ) :
    Disjoint ({x : unitCube n | 0 < ∑ i, y i * x.1 i + (-t)})
             ({x : unitCube n | ∑ i, y i * x.1 i + (-t) = 0}) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x; simp; intro h1 h2; linarith

/-! ## Pushforward equality on `ℝ` via `ext_of_Ici` -/

/-- The pushforwards of the positive and negative Jordan parts along `cubeLinearFunc y`
agree on all `Ici t` sets. -/
lemma map_cubeLinearFunc_Ici_eq (μ : SignedMeasure (unitCube n))
    (h : ∀ (y : Fin n → ℝ) (θ : ℝ),
      μ {x | 0 < ∑ i, y i * x.1 i + θ} = 0 ∧ μ {x | ∑ i, y i * x.1 i + θ = 0} = 0)
    (y : Fin n → ℝ) (t : ℝ) :
    (Measure.map (cubeLinearFunc y) μ.toJordanDecomposition.posPart) (Ici t) =
    (Measure.map (cubeLinearFunc y) μ.toJordanDecomposition.negPart) (Ici t) := by
  set muPos := μ.toJordanDecomposition.posPart with hmuPos
  set muNeg := μ.toJordanDecomposition.negPart with hmuNeg
  have h_meas : Measurable (cubeLinearFunc y) := measurable_cubeLinearFunc y
  rw [Measure.map_apply h_meas measurableSet_Ici,
    Measure.map_apply h_meas measurableSet_Ici]
  rw [ici_preimage_eq_union y t]
  have hA : MeasurableSet {x : unitCube n | 0 < ∑ i, y i * x.1 i + (-t)} :=
    measurableSet_fourier_halfspace y (-t)
  have hB : MeasurableSet {x : unitCube n | ∑ i, y i * x.1 i + (-t) = 0} :=
    measurableSet_fourier_hyperplane y (-t)
  have hdisj : Disjoint ({x : unitCube n | 0 < ∑ i, y i * x.1 i + (-t)})
      ({x : unitCube n | ∑ i, y i * x.1 i + (-t) = 0}) :=
    disjoint_halfspace_hyperplane y t
  rw [measure_union hdisj hB, measure_union hdisj hB]
  have h_hyp := h y (-t)
  rcases h_hyp with ⟨hA_zero, hB_zero⟩
  have hA_eq : muPos {x : unitCube n | 0 < ∑ i, y i * x.1 i + (-t)} =
      muNeg {x : unitCube n | 0 < ∑ i, y i * x.1 i + (-t)} :=
    posPart_eq_negPart_of_signedMeasure_eq_zero μ _ hA hA_zero
  have hB_eq : muPos {x : unitCube n | ∑ i, y i * x.1 i + (-t) = 0} =
      muNeg {x : unitCube n | ∑ i, y i * x.1 i + (-t) = 0} :=
    posPart_eq_negPart_of_signedMeasure_eq_zero μ _ hB hB_zero
  rw [hA_eq, hB_eq]

/-- The pushforwards of the positive and negative Jordan parts along any linear functional
`cubeLinearFunc y` are equal as measures on `ℝ`. -/
lemma map_cubeLinearFunc_eq (μ : SignedMeasure (unitCube n))
    (h : ∀ (y : Fin n → ℝ) (θ : ℝ),
      μ {x | 0 < ∑ i, y i * x.1 i + θ} = 0 ∧ μ {x | ∑ i, y i * x.1 i + θ = 0} = 0)
    (y : Fin n → ℝ) :
    Measure.map (cubeLinearFunc y) μ.toJordanDecomposition.posPart =
    Measure.map (cubeLinearFunc y) μ.toJordanDecomposition.negPart := by
  set muPos := μ.toJordanDecomposition.posPart with hmuPos
  set muNeg := μ.toJordanDecomposition.negPart with hmuNeg
  have h_fin : IsFiniteMeasure (Measure.map (cubeLinearFunc y) muPos) := by
    infer_instance
  refine Measure.ext_of_Ici (Measure.map (cubeLinearFunc y) muPos)
    (Measure.map (cubeLinearFunc y) muNeg) (fun t => ?_)
  exact map_cubeLinearFunc_Ici_eq μ h y t

/-! ## Fourier uniqueness on the ambient Euclidean space -/

/-- The inner product of `toEuclidean v` with `t` equals the standard dot product of `v`
with the underlying function of `t`. -/
lemma inner_toEuclidean_eq (v : Fin n → ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (toEuclidean v) t =
    ∑ i, (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n) t) i * v i := by
  have : t = toEuclidean (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n) t) := by
    simp [toEuclidean]
  rw [this]
  simp [toEuclidean, PiLp.inner_apply, mul_comm]

/-- The function `x ↦ inner ℝ (toEuclidean (x.1)) t` on the cube equals `cubeLinearFunc`
of the underlying function of `t`. -/
lemma inner_toEuclidean_comp_val_eq_cubeLinearFunc (t : EuclideanSpace ℝ (Fin n)) :
    (fun x : unitCube n => inner ℝ (toEuclidean (x.1)) t) =
    cubeLinearFunc (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n) t) := by
  ext x
  simp [inner_toEuclidean_eq, cubeLinearFunc]

/-- The characteristic functions of the pushforwards of the positive and negative Jordan parts
to the ambient Euclidean space agree at every frequency. -/
lemma charFun_map_toEuclidean_eq (μ : SignedMeasure (unitCube n))
    (h : ∀ (y : Fin n → ℝ) (θ : ℝ),
      μ {x | 0 < ∑ i, y i * x.1 i + θ} = 0 ∧ μ {x | ∑ i, y i * x.1 i + θ = 0} = 0) :
    charFun (Measure.map (toEuclidean ∘ Subtype.val) μ.toJordanDecomposition.posPart) =
    charFun (Measure.map (toEuclidean ∘ Subtype.val) μ.toJordanDecomposition.negPart) := by
  set muPos := μ.toJordanDecomposition.posPart with hmuPos
  set muNeg := μ.toJordanDecomposition.negPart with hmuNeg
  set φ := toEuclidean ∘ Subtype.val with hφ
  have hφ_cont : Continuous φ := by
    unfold φ toEuclidean
    refine Continuous.comp ?_ continuous_subtypeVal
    exact (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm.continuous
  have hφ_meas_pos : AEMeasurable φ muPos := hφ_cont.measurable.aemeasurable
  have hφ_meas_neg : AEMeasurable φ muNeg := hφ_cont.measurable.aemeasurable
  ext t
  rw [charFun_map_eq_charFun_map_inner_one hφ_meas_pos t,
    charFun_map_eq_charFun_map_inner_one hφ_meas_neg t]
  have h_inner_eq : (fun x : unitCube n => inner ℝ (φ x) t) =
      cubeLinearFunc (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n) t) := by
    unfold φ
    ext x
    simp [inner_toEuclidean_eq, cubeLinearFunc]
  rw [h_inner_eq]
  rw [map_cubeLinearFunc_eq μ h (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n) t)]

/-! ## Main theorem -/

/-- **Cybenko's Lemma 1 (measure-theoretic half)**: If a finite signed Borel measure `μ` on the
unit cube vanishes on all open halfspaces `{x | 0 < yᵀx + θ}` and all hyperplanes
`{x | yᵀx + θ = 0}`, then `μ = 0`.

This is the measure-theoretic core of Cybenko's discriminativity argument, proved
independently of any sigmoidal activation.  The proof uses the Jordan decomposition, pushforward
measures on `ℝ`, and Fourier uniqueness (`Measure.ext_of_charFun`) on the ambient Euclidean
space. -/
theorem signedMeasure_eq_zero_of_halfspace_hyperplane_vanishing
    (μ : SignedMeasure (unitCube n))
    (h : ∀ (y : Fin n → ℝ) (θ : ℝ),
      μ {x | 0 < ∑ i, y i * x.1 i + θ} = 0 ∧ μ {x | ∑ i, y i * x.1 i + θ = 0} = 0) :
    μ = 0 := by
  set muPos := μ.toJordanDecomposition.posPart with hmuPos
  set muNeg := μ.toJordanDecomposition.negPart with hmuNeg
  set φ := toEuclidean ∘ Subtype.val with hφ
  -- Step 1: characteristic functions of the pushed-forward measures agree
  have h_charFun : charFun (Measure.map φ muPos) = charFun (Measure.map φ muNeg) :=
    charFun_map_toEuclidean_eq μ h
  -- Step 2: by Fourier uniqueness, the pushed-forward measures are equal
  have h_map_eq : Measure.map φ muPos = Measure.map φ muNeg := by
    have h_fin_pos : IsFiniteMeasure (Measure.map φ muPos) := by infer_instance
    have h_fin_neg : IsFiniteMeasure (Measure.map φ muNeg) := by infer_instance
    exact Measure.ext_of_charFun h_charFun
  -- Step 3: φ is a measurable embedding, so Measure.map φ is injective
  have h_phi_embed : MeasurableEmbedding φ := by
    unfold φ toEuclidean
    refine MeasurableEmbedding.comp ?_ ?_
    · exact ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm.toHomeomorph).measurableEmbedding
    · have h_meas : MeasurableSet (unitCube n) :=
        (isCompact_unitCube n).isClosed.measurableSet
      exact MeasurableEmbedding.subtypeVal h_meas
  -- Step 4: pull back to get muPos = muNeg on the cube
  have h_eq : muPos = muNeg :=
    h_phi_embed.map_injective h_map_eq
  -- Step 5: conclude μ = muPos - muNeg = 0
  have h_jordan : μ.toJordanDecomposition.toSignedMeasure = μ :=
    SignedMeasure.toSignedMeasure_toJordanDecomposition μ
  rw [← h_jordan]
  unfold JordanDecomposition.toSignedMeasure
  have h_eq' : μ.toJordanDecomposition.posPart = μ.toJordanDecomposition.negPart := by
    rw [← hmuPos, ← hmuNeg, h_eq]
  have h_toSigned : μ.toJordanDecomposition.posPart.toSignedMeasure =
      μ.toJordanDecomposition.negPart.toSignedMeasure :=
    Measure.toSignedMeasure_congr h_eq'
  rw [h_toSigned]
  simp

end CybenkoApproximation
