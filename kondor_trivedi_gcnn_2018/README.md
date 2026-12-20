# Equivariance and convolution on groups in Lean

A Lean 4 + Mathlib formalization of selected parts of
*On the Generalization of Equivariance and Convolution in Neural Networks to the Action of Compact Groups*
by Risi Kondor and Shubhendu Trivedi (ICML 2018;
[arXiv:1802.03690](https://arxiv.org/abs/1802.03690)).

The project intentionally has several versions of the same ideas:

- **generic**: dependent network and layer definitions, independent of finite or compact groups;
- **finite**: readable scalar definitions using finite sums;
- **compact**: scalar definitions using Haar integrals and explicit invariance/integrability predicates.

## Read this first: proved versus not yet formalized

**A Lean `theorem` is proved. A `def ... : Prop` only states a proposition.**
All declarations currently named `forwardStatement` are proved `theorem`s; the historical name was
retained when the original specifications were proved. There are no unproved `forwardStatement`
definitions in the project.

| Result | Finite single layer | Finite multilayer | Compact single layer | Compact multilayer |
|---|---|---|---|---|
| Definitions | Done, scalar | Done, scalar | Done, function-level Haar formulation | Done, function-level Haar formulation |
| Forward: convolution ⇒ equivariance | **Proved for arbitrary convolutional layers** | **Proved** | **Proved on integrable inputs** | **Proved on integrable activation sequences** |
| Backward: equivariance ⇒ convolution | **Proved for linear `φ`; full layer with injective `σ`** | **Proved layerwise, by reachability, and by surjectivity; unrestricted version disproved** | **Proved for linear HS `T`; full `L²` layer with injective `σ` under explicit a.e. hypotheses** | Not formalized |

The finite multilayer backward theorem assumes `LayerwiseLinear`, `LayerwiseInjective`, and
`FullLayerEquivariant`. The last predicate requires each full layer `σ ℓ ∘ φ ℓ` to be equivariant
separately; it does not assume only end-to-end `ActivationEquivariant`. The module
`Finite/EndToEndCounterexample.lean` proves that this distinction is necessary: it constructs a
network satisfying `ActivationEquivariant`, `LayerwiseLinear`, and `LayerwiseInjective`, but neither
`FullLayerEquivariant` nor `IsConvolutional`. The finite surjectivity theorem
`isConvolutional_of_fullLayerSurjective` instead assumes `N.toGeneric.FullLayerSurjective` together
with `N.toGeneric.ActivationEquivariant`; the generic reachability development derives
`FullLayerEquivariant` from those hypotheses. The weaker `isConvolutional_of_reachable` makes the
condition explicit as `∀ ℓ, Reachable N.toGeneric ℓ.castSucc`; it imposes no reachability condition
on the final layer.

The compact arbitrary-layer theorems retain normalized-Haar/probability antecedents from their
paper-facing specifications, although their proofs use only the convolution equation and explicit
integrability hypotheses. Normalized Haar right invariance provides one sufficient route for
constructing the concrete descended integral layer.

The generic telescope supports different channel types at different layers. The concrete
finite and compact specializations are nevertheless **scalar-valued**. Full vector/matrix-valued
convolution from the paper's Definition 7 is not yet formalized.

The original compact files define the Haar-integral formula on ordinary functions using Mathlib's
totalized Bochner integral. The newer `Compact/QuotientL2.lean`, `Compact/InvariantDescent.lean`,
`Compact/KernelInvariance.lean`, `Compact/GroupHSConverse.lean`,
`Compact/QuotientHSConverse.lean`, and `Compact/InjectiveHSConverse.lean` modules additionally
develop quotient `L²` spaces and prove a restricted Hilbert–Schmidt single-layer converse and its
injective-activation corollary. They do not formalize the paper's unrestricted
multilayer theorem, and the proof does not rely on a quotient Peter–Weyl decomposition.

## Directory and paper map

| File | Paper location | Contents | Status |
|---|---|---|---|
| `CompactGroupCNN/Core/Basic.lean` | §3.1–3.2, Definition 2 | Induced actions, equivariance, pointwise maps, composition, injective cancellation | **Proved definitions and lemmas** |
| `CompactGroupCNN/Network/Generic.lean` | §3, Definitions 1 and 3; §5 forward proof | Generic single layers, dependent multilayer networks, activation relations | **Generic single- and multilayer forward theorems proved** |
| `CompactGroupCNN/Network/Reachability.lean` | §3, Definition 3; reachability repair for §5 reverse direction | Canonical activations, explicit `Reachable`, full-layer surjectivity | **Explicit reachability implies full-layer equivariance; surjectivity is a corollary** |
| `CompactGroupCNN/Finite/QuotientConvolution.lean` | §4, Definition 4/equation (8), Case III; Appendix C, Lemma 1; §5 forward proof | Coset lifts, finite quotient convolution, descent, linearity, single-layer equivariance | **Proved definitions and theorems** |
| `CompactGroupCNN/Finite/Fourier.lean` | §4.2, equations (13)–(14); Appendix D | Finite group convolution and matrix Fourier transform | **Proved group-case convolution theorem** |
| `CompactGroupCNN/Finite/SingleLayer.lean` | §5, Definition 5 and Theorem 1, scalar single-layer specialization | Arbitrary and concrete finite convolutional layers | **Forward direction proved** |
| `CompactGroupCNN/Finite/Converse.lean` | §5, Theorem 1, linear single-layer converse; Appendix E goal | Delta functions, kernel invariance, double-coset descent, filter reconstruction | **Complex-linear single-layer converse proved** |
| `CompactGroupCNN/Finite/InjectiveConverse.lean` | §5, Theorem 1 reverse direction with pointwise activation | Injective activation cancellation and full nonlinear-layer reconstruction | **Converse proved for injective `σ`** |
| `CompactGroupCNN/Finite/Multilayer.lean` | §3, Definition 3; §5, Definition 5 and Theorem 1 | Finite scalar network telescope, filters, activations, convolutional predicate | **Forward direction proved** |
| `CompactGroupCNN/Finite/MultilayerConverse.lean` | §5, Theorem 1 reverse direction under layerwise hypotheses | Layerwise linearity/injectivity, separate full-layer equivariance, filter construction | **Layerwise multilayer converse proved** |
| `CompactGroupCNN/Finite/ReachabilityConverse.lean` | §5, Theorem 1 reverse direction with explicit reachability | Finite converse using reachability at each `ℓ.castSucc` | **Converse proved with explicit intermediate reachability** |
| `CompactGroupCNN/Finite/SurjectivityConverse.lean` | §5, Theorem 1 reverse direction with full-layer surjectivity | Surjectivity implies reachability, then applies the explicit-reachability converse | **Surjectivity converse proved as a corollary** |
| `CompactGroupCNN/Finite/EndToEndCounterexample.lean` | §3, Definition 3 versus §5, Theorem 1 reverse direction | Explicit two-layer network over `Multiplicative (ZMod 2)` | **Unrestricted end-to-end converse disproved** |
| `CompactGroupCNN/Compact/Convolution.lean` | §1, equation (1); §4, equation (6); §5 forward proof | Haar-integral convolution, bi-invariance, integrability, quotient descent | **Right invariance, descent, and equivariance proved** |
| `CompactGroupCNN/Compact/SingleLayer.lean` | §5, scalar compact single-layer specialization | Compact layer, convolutional predicate, concrete integral filter layer | **Forward direction proved on integrable inputs** |
| `CompactGroupCNN/Compact/Multilayer.lean` | §3, Definition 3; §5, Definition 5 and Theorem 1 | Compact scalar network telescope and convolutional predicate | **Forward direction proved on integrable activation sequences** |
| `CompactGroupCNN/Compact/QuotientL2.lean` | Analytic quotient setup for §4–5 | Pushforward quotient measures, invariant measures, `L²` pullbacks, and translation compatibility | **Proved definitions and lemmas** |
| `CompactGroupCNN/Compact/InvariantDescent.lean` | Analytic kernel descent for §5 converse | Haar averaging and descent of invariant `Lᵖ` functions through a measurable section | **Proved definitions and lemmas** |
| `CompactGroupCNN/Compact/KernelInvariance.lean` | Analytic kernel step for §5 converse | Equivariant integral operators have diagonally invariant `L²` kernels | **Proved** |
| `CompactGroupCNN/Compact/GroupHSConverse.lean` | Group case of the restricted §5 converse | Hilbert–Schmidt kernel extraction and reconstruction of an `L²` convolution filter on `G` | **Proved** |
| `CompactGroupCNN/Compact/QuotientHSConverse.lean` | Restricted analytic form of §5, Theorem 1 | Quotient HS kernel descent, a.e. bi-invariant filter, and pulled-back convolution representation | **Proved for one linear HS layer** |
| `CompactGroupCNN/Compact/InjectiveHSConverse.lean` | §5 reverse direction with pointwise activation | Full `L²` layer, a.e. pointwise activation, and injective cancellation | **Proved for one HS preactivation layer with injective `σ`** |

## What is actually proved

### Generic actions, layers, and networks

`Core/Basic.lean` proves the basic laws for

```lean
inducedAction g f x = f (g⁻¹ • x)
```

including identity, multiplication, composition of equivariant maps, and preservation by
pointwise nonlinearities. These definitions and lemmas do not require finiteness or compactness.

`Network/Generic.lean` proves:

- `Layer.forwardStatement`: an equivariant layer map remains equivariant after composition with
  its pointwise activation;
- `Network.forwardStatement`: if every linear layer map is equivariant, then transformed inputs
  produce correspondingly transformed activations at every layer.

The multilayer proof is an induction over the dependent `Fin` telescope. It uses the activation
equations directly and needs no additional hypothesis on the pointwise nonlinearities.

### Finite quotient convolution

`Finite/QuotientConvolution.lean` formalizes left cosets `G ⧸ H`, right cosets, and double
cosets `H \ G / K`. It proves:

- the left/right invariance of coset lifts (Appendix C, Lemma 1);
- descent of a right-`K`-invariant function on `G` to `G ⧸ K`;
- right-`K` invariance of the lifted quotient convolution;
- linearity of the resulting layer;
- equivariance of the layer and of its composition with a pointwise nonlinearity.

For `f : G ⧸ H → R` and `χ : H \ G / K → R`, the proved finite formula is

```lean
quotientConvolution H K f χ u =
  ∑ v : G, leftCosetLift f (u * v⁻¹) * doubleCosetLift χ v
```

This is equation (8), including Case III. The reduced representative formulas and normalization
factors in equations (9)–(12) are not separately formalized.

### Finite single- and multilayer forward direction

`Finite/SingleLayer.lean` proves `SingleLayer.forwardStatement` for **every** layer satisfying
`IsConvolutional`, not only for the concrete constructor. The proof identifies the arbitrary layer
with `quotientConvLayer` by quotient induction and applies the proved convolution equivariance.
The concrete `ofFilter` interface and its theorems are also preserved:

- `ofFilter_isConvolutional`;
- `ofFilter_forward`;
- `ofFilter_forwardStatement`.

`Finite/Multilayer.lean` proves `Network.forwardStatement`: a finite scalar network whose layers
all satisfy `IsConvolutional` is activation-equivariant. It derives layerwise equivariance and
applies the generic telescope induction. `ofFilters_forward` gives the result directly for a
network constructed from double-coset filters.

These are scalar finite-group versions of the forward direction of Theorem 1. The single-layer,
layerwise multilayer, explicit-reachability, and full-layer-surjectivity converses are proved
separately below. The unrestricted end-to-end multilayer converse is disproved by the counterexample
below; unrestricted compact converses remain unformalized, while the restricted Hilbert–Schmidt
single-layer converse is described below.

### Finite linear single-layer converse

`Finite/Converse.lean` proves `finite_singleLayer_converse`. For a complex-linear map

```lean
phi : (G ⧸ H → ℂ) →ₗ[ℂ] (G ⧸ K → ℂ)
```

on a finite group, equivariance of `phi` implies the existence of a double-coset filter `χ` such
that

```lean
phi f (QuotientGroup.mk u) = quotientConvolution H K f χ u
```

for every `f` and `u`. The proof expands `f` in the identity-coset delta basis, defines the raw
kernel by evaluating `phi` on that delta, and proves:

- left-`H` invariance from equivariance and invariance of the identity-coset delta;
- right-`K` invariance from the output quotient;
- descent of the normalized kernel to `DoubleCoset H K`;
- reconstruction of `phi` by linearity and finite-sum reindexing.

Because `quotientConvolution` sums over every `v : G` without dividing by a coset size, the delta
expansion counts each quotient representative `Nat.card H` times. The constructed filter therefore
contains the factor `(Nat.card H : ℂ)⁻¹`.

This basic converse concerns the **linear map `phi` before any pointwise activation**. An
arbitrary nonlinear map is not covered: for example, a nonzero constant map is equivariant but is
not linear and need not be convolutional. The next section adds full layers with injective
pointwise activations.

### Finite injective-activation converse

`Core/Basic.lean` proves `equivariant_of_pointwise_comp_injective`: if `σ` is injective and the
full map `fun f => pointwise σ (phi f)` is equivariant, then `phi` is equivariant. The proof
cancels `σ` pointwise; no linearity of `σ` is needed.

`Finite/InjectiveConverse.lean` combines this with `finite_singleLayer_converse` and proves:

- `finite_singleLayer_injectiveActivation_converse`: equivariance of the full layer with injective
  `σ` yields a double-coset filter representing the linear preactivation map `phi`;
- `finite_singleLayer_injectiveActivation_converse_layer`: the full nonlinear layer equals
  `pointwise σ` applied to the corresponding `quotientConvLayer`.

Thus the full layer may be nonlinear, but `phi` remains complex-linear and `σ` must be injective.
Noninjective activations such as ordinary ReLU are not covered. The end-to-end multilayer converse
is false without additional reachability or layerwise hypotheses, as the counterexample below
shows: equivariance of generated activation sequences does not isolate the internal layers.

### Finite layerwise multilayer converse

`Finite/MultilayerConverse.lean` defines three predicates on a finite complex scalar `Network`:

- `LayerwiseLinear`: every preactivation map `N.φ ℓ` satisfies `IsLinearMap ℂ`;
- `LayerwiseInjective`: every pointwise activation `N.σ ℓ` is injective;
- `FullLayerEquivariant`: every full layer `fun f => pointwise (N.σ ℓ) (N.φ ℓ f)` is equivariant
  separately.

The theorem `isConvolutional_of_fullLayerEquivariant` combines these hypotheses to prove
`N.IsConvolutional`. For each layer, it bundles the linearity proof with `IsLinearMap.mk'`,
applies `finite_singleLayer_injectiveActivation_converse`, and chooses the resulting filter `χ ℓ`.
The resulting family of filters is exactly the witness required by the existing
`Network.IsConvolutional` predicate.

This is a **layerwise multilayer backward theorem**. It does not derive the same conclusion from
end-to-end `N.toGeneric.ActivationEquivariant` alone; the next section gives a counterexample
showing that this stronger claim is false without additional hypotheses.

### Finite end-to-end counterexample

`Finite/EndToEndCounterexample.lean` constructs an explicit network `N` over
`G = Multiplicative (ZMod 2)` with two layers, trivial subgroups, and complex scalar activations.
Writing `g` for the nontrivial group element, its preactivation maps are

```lean
phi0 f = 0
phi1 f = fun _ => f (QuotientGroup.mk 1) - f (QuotientGroup.mk g)
```

and both activations are `σ z = z + 1`. The module proves:

- `sigma_injective` and `sigma_not_isLinearMap`: the activation is injective but nonlinear;
- `N_layerwiseLinear` and `N_layerwiseInjective`: both preactivation maps are linear and both
  activations are injective;
- `N_activationEquivariant`: every generated post-input activation is the constant function `1`,
  which is invariant under every induced action, so `N.toGeneric.ActivationEquivariant` holds;
- `N_notFullLayerEquivariant`: the second full layer is not equivariant on arbitrary inputs;
- `N_notIsConvolutional`: the second preactivation map is explicitly non-equivariant, whereas every
  `quotientConvLayer` is equivariant, so no family of filters can represent `N`.

The first layer collapses every input to a constant function, and the second preactivation map
vanishes on constants. Consequently, the input that exposes the second layer's non-equivariance is
unreachable from the network input. This is exactly the distinction between
`ActivationEquivariant` and `FullLayerEquivariant`.

Thus end-to-end activation equivariance does **not** imply convolutionality without additional
reachability or layerwise hypotheses, even with linear preactivation maps and injective nonlinear
activations. This does not contradict `isConvolutional_of_fullLayerEquivariant`, because the
counterexample fails that theorem's `FullLayerEquivariant` hypothesis.

### Finite explicit reachability

`Network/Reachability.lean` defines

```lean
Network.Reachable N ℓ :=
  ∀ f : N.X ℓ → N.V ℓ, ∃ input, N.activations input ℓ = f
```

Thus `Reachable N ℓ` says that every function at layer `ℓ` is the canonical activation at that layer
for some original input. The theorem `fullLayerEquivariant_of_reachable` proves:

```text
(∀ ℓ : Fin L, Reachable N ℓ.castSucc) →
ActivationEquivariant N → FullLayerEquivariant N
```

Only the indices `ℓ.castSucc` are constrained, so the final layer has no reachability requirement.
For `L = 1`, the remaining condition `Reachable N 0` is automatic by `activations_zero`; only
`L = 0` makes the quantifier literally empty.

`Finite/ReachabilityConverse.lean` packages this as `isConvolutional_of_reachable`: together with
`LayerwiseLinear` and `LayerwiseInjective`, explicit intermediate reachability and
`ActivationEquivariant` imply `IsConvolutional`.

### Finite surjectivity repair

`Network/Reachability.lean` defines canonical activation sequences `Network.activations N input`
using dependent `Fin.induction`. It proves their zero and successor equations and shows that they
satisfy `Network.IsActivation`.

The predicate

```lean
Network.FullLayerSurjective N :=
  ∀ ℓ : Fin L, Function.Surjective (fun f => pointwise (N.σ ℓ) (N.φ ℓ f))
```

requires **every full layer** to be surjective. Under this uniform hypothesis,
`exists_input_activations_eq` proves that every function at every intermediate layer is reachable:
it is the canonical activation at that layer for some original input. The proof is by dependent
`Fin.induction`, using surjectivity of the preceding full layer at each step.

`fullLayerEquivariant_of_activationEquivariant` then proves:

```text
FullLayerSurjective N → ActivationEquivariant N → FullLayerEquivariant N
```

For an arbitrary input `f` to layer `ℓ`, reachability supplies an original input whose activation
at `ℓ.castSucc` is `f`. Comparing the canonical activation sequences for that input and its
transformed version gives the required equivariance equation at `ℓ`.

`reachable_of_fullLayerSurjective` shows that full-layer surjectivity implies `Reachable` at every
index. The original `fullLayerEquivariant_of_activationEquivariant` is now a wrapper around the
explicit-reachability theorem. `Finite/SurjectivityConverse.lean` similarly proves
`isConvolutional_of_fullLayerSurjective` by applying `isConvolutional_of_reachable`:

```text
LayerwiseLinear → LayerwiseInjective → FullLayerSurjective →
  ActivationEquivariant → IsConvolutional
```

for a finite complex scalar network. This is a **sufficient repair**, not a necessary condition:
requiring every full layer to be surjective is stronger than explicit intermediate reachability,
which is itself stronger than necessary for convolutionality. The earlier counterexample fails
surjectivity because its first full layer is constant and therefore not surjective.

### Finite Fourier convolution

`Finite/Fourier.lean` proves, for finite `G`, complex-valued `f g : G → ℂ`, and a matrix
representation `ρ : G →* Matrix (Fin n) (Fin n) ℂ`,

```lean
fourierTransform ρ (groupConv f g) =
  fourierTransform ρ f * fourierTransform ρ g
```

This is Proposition 2/equation (14) **for functions on the group**, not yet for all quotient
combinations. Irreducibility is not needed for this algebraic identity.

### Compact Haar integral and quotient descent

`Compact/Convolution.lean` defines the scalar Haar-integral formula

```lean
convolution μ f χ u =
  ∫ v, f (QuotientGroup.mk (u * v⁻¹)) * χ v ∂μ
```

and proves:

- `convolution_inducedAction`: the integral has the required translation/equivariance identity;
- `convolution_mul_right`: right-`K` invariance of the filter implies right-`K` invariance of the
  convolution in the output representative, assuming a right-invariant measure;
- `isMulRightInvariant_of_isHaarMeasure_of_compactSpace`: a normalized Haar probability measure
  on a compact topological group is right-invariant;
- `descendLeftCoset` and `quotientConvLayer`: a right-invariant integral descends to `G ⧸ K`;
- `quotientConvLayer_equivariant`: the concrete descended convolution layer is equivariant for all
  ordinary functions under Mathlib's totalized integral; the arbitrary-layer network theorems use
  the more meaningful integrable-input restrictions described below.

The normalized-Haar theorem uses uniqueness of Haar measure on a compact group and the fact that
both the measure and its right translate have total mass one.

### Compact single- and multilayer forward direction

`Compact/SingleLayer.lean` proves `SingleLayer.forwardStatement` for an arbitrary layer satisfying
`ConvolutionalWith χ`. The conclusion `EquivariantOn χ` is restricted to inputs for which the
original and transformed convolution integrands are integrable. It also defines a concrete
`ofFilter` layer and proves `ofFilter_convolutionalWith`.

For an arbitrary layer already given as a function on quotients, the equivariance proof needs only
its convolution equation and the algebraic translation identity. The normalized-Haar hypotheses
are retained in the paper-facing statement but are not used in this arbitrary-layer proof.
`isMulRightInvariant_of_isHaarMeasure_of_compactSpace` provides one sufficient route to the
right-invariance required by the concrete descended integral layer; `ofFilter` also accepts any
measure with a direct `Measure.IsMulRightInvariant` instance.

`Compact/Multilayer.lean` proves `Network.forwardStatement` by induction over the activation
telescope. `ActivationEquivariantOn` assumes `IntegrableActivations` for both the original and
transformed activation sequences; these hypotheses supply exactly the integrability needed at each
layer. The proof does not extend arbitrary layer maps to nonintegrable inputs.

These are function-level scalar compact-group versions of the forward direction. They are not an
`L²` theorem and do not formalize the compact converse.

### Restricted compact Hilbert–Schmidt converse

The new analytic modules prove a deliberately narrower converse. Let `ν = TauCeti.haarProb G` be
normalized Haar probability, and let `ν_H = quotientMeasure ν H` and `ν_K = quotientMeasure ν K`
be its pushforwards to the left-coset spaces. For a continuous linear map

```lean
T : Lp ℂ 2 ν_H →L[ℂ] Lp ℂ 2 ν_K
```

the theorems assume `TauCeti.schattenGauge 2 T < ∞` and equivariance under `lpTranslateQuotient`.
They also assume `MeasurableMul₂ G` and `MeasurableInv G`; these instances are automatic for
second-countable compact groups, hence for compact Lie groups. The subgroups may in particular be
closed, as in the paper.

`Compact/GroupHSConverse.lean` proves the group case `group_hs_converse`.
`Compact/QuotientHSConverse.lean` proves `quotient_hs_converse`, which reconstructs an `L²`
kernel on `G × G` factoring as `χ (y⁻¹ * x)`, and `quotient_hs_converse_convolution`, which gives
an `L²` filter `χ : G → ℂ` with a.e. left-`H` and right-`K` invariance and the representation

```lean
((T f : G ⧸ K → ℂ) ∘ (QuotientGroup.mk : G → G ⧸ K)) =ᵐ[ν]
  fun u => convolution ν (f : G ⧸ H → ℂ) χ u
```

for every `f : Lp ℂ 2 ν_H`. The output is pulled back along `G → G ⧸ K` so that the formula is
well-defined without choosing a pointwise representative of an only-a.e.-invariant filter. The
filter lives on `G`; no measure on a double-coset quotient is constructed. Its a.e. bi-invariance
is the appropriate `L²` double-coset condition.

This linear theorem is **not** the paper's Theorem 1 verbatim. It covers one linear
Hilbert–Schmidt layer with `L²` filters and almost-everywhere equalities. The next subsection
describes the separate injective-activation corollary. Neither result covers a multilayer
network, a merely bounded operator, or pointwise double-coset descent. In particular, boundedness
alone would not suffice: the identity on infinite-dimensional `L²(G)` is equivariant but has no
`L²` integral kernel. The unrestricted compact converse and the compact multilayer converse
remain open.

### Compact injective-activation corollary

`Compact/InjectiveHSConverse.lean` proves `quotient_hs_injectiveActivation_converse`. It keeps
the group, quotient-measure, and `schattenGauge 2 T < ∞` hypotheses above, but **derives** the
linear equivariance of `T` instead of assuming it. It takes a full-layer map and activation

```lean
A : Lp ℂ 2 ν_H → Lp ℂ 2 ν_K
σ : ℂ → ℂ
```

with `Function.Injective σ`, the pointwise representation

```lean
∀ f, (A f : G ⧸ K → ℂ) =ᵐ[ν_K] fun x => σ ((T f : G ⧸ K → ℂ) x)
```

and full-layer equivariance as an equality of `L²` classes:

```lean
∀ g f, A (lpTranslateQuotient ν H g f) =
  lpTranslateQuotient ν K g (A f)
```

Thus `A` is the actual full-layer map landing in `L²`, and `hA` says that it is pointwise `σ`
after the linear preactivation `T` almost everywhere. Injectivity cancels `σ` almost everywhere,
so the linear converse applies. The conclusion is

```lean
((A f : G ⧸ K → ℂ) ∘ (QuotientGroup.mk : G → G ⧸ K)) =ᵐ[ν]
  fun u => σ (convolution ν (f : G ⧸ H → ℂ) χ u)
```

for every `f`. No linearity or measurability of `σ` is needed beyond these hypotheses; the
analytic requirements are carried by `A` landing in `L²` and by the two displayed assumptions.
This remains a single-layer result, and noninjective activations such as ordinary ReLU are still
not covered.

## What the definitions mean

### Generic single layers and network telescopes

`Network/Generic.lean` defines:

- `Layer`: a layer map `φ` and a pointwise nonlinearity `σ`;
- `Network`: indexed index spaces `X ℓ`, channel types `V ℓ`, group actions, layer maps, and
  nonlinearities;
- `Network.IsActivation`: the relation saying that `f` is a valid sequence of activations;
- `Network.LayerEquivariant`: equivariance of every layer map;
- `Network.ActivationEquivariant`: transformed inputs produce correspondingly transformed
  activations at every layer.

The indexed family is a **telescope** because each layer's input and output types may depend on
its position. A plain list of identically typed layers cannot express this directly.

### Finite multilayer networks

`Finite/Multilayer.lean` specializes the telescope to:

- subgroups `H ℓ` with index spaces `G ⧸ H ℓ`;
- scalar activations in a commutative semiring `R`;
- arbitrary layer maps `φ ℓ` and nonlinearities `σ ℓ`;
- `IsConvolutional`, saying that every `φ ℓ` agrees with finite quotient convolution for some
  double-coset filter `χ ℓ`;
- `ofFilters`, a concrete network built directly from filters.

### Compact single and multilayer networks

`Compact/Convolution.lean` also defines:

- `BiInvariant H K χ`: left-`H` and right-`K` invariance of the filter lift;
- `IntegrableConvolution μ f χ`: integrability at every output representative.

`Compact/SingleLayer.lean` and `Compact/Multilayer.lean` define arbitrary layer maps,
`ConvolutionalWith` for a specified filter, and the existential `IsConvolutional` predicate.
The convolution equation in `ConvolutionalWith` is required only for integrable inputs. Their
forward theorems use `EquivariantOn` or `ActivationEquivariantOn`, with `IntegrableActivations`
for multilayer networks. Thus integrability is required for the inputs and activation sequences
being transformed, **not for literally every function**. Normalized Haar measure and compatible
topological-group/Borel structures are explicit in the compact forward statements.

## Conventions

- Left cosets use Mathlib's `G ⧸ H`. A function on `G` descends to this type when it is
  invariant under right multiplication by `H`.
- Double cosets use the relation `b = h * a * k` with `h : H` and `k : K`.
- Proved finite convolution theorems assume `[Fintype G]`; quotient convolution is generic over
  a commutative semiring, while the Fourier module uses `ℂ`.
- Compact definitions use a measure on `G` and Mathlib's totalized Bochner integral. Concrete
  quotient descent assumes `MeasurableMul G` and `Measure.IsMulRightInvariant μ`; the normalized
  compact Haar theorem derives the latter. Arbitrary-layer forward statements additionally use
  the explicit integrability predicates described above.
- Quotient `L²` spaces use the pushforward measures `quotientMeasure ν H`; the restricted HS
  converse additionally assumes joint measurability of multiplication and measurability of
  inversion on `G`.

## Next proof milestones

1. Extend the single-layer converse to noninjective activations such as ReLU using additional
   range or structural hypotheses.
2. Weaken explicit intermediate reachability to range-restricted hypotheses for non-surjective
   activations such as ReLU.
3. Extend the restricted compact HS converse to merely bounded equivariant operators using
   distributional or approximate-identity kernels, and construct a double-coset quotient measure
   if a pointwise filter on `H \ G / K` is desired.
4. Prove a compact multilayer converse under explicit layerwise or reachability hypotheses.
5. Add the paper's vector/matrix-valued channels (Definition 7) to the concrete specializations.

## LaTeX companion

The [compiled mathematical companion](latex/kondor-trivedi.pdf) covers the generic,
finite, and compact formalizations, including the restricted Hilbert–Schmidt
converse and a classical circle/Fourier interpretation. Its
[LaTeX source](latex/kondor-trivedi.tex) links each principal declaration to the
exact source lines at Lean commit `d34cd5d412aef9101583e1f025862cc723181f4c`.

Build the PDF with [Tectonic](https://tectonic-typesetting.github.io/):

```sh
cd latex
tectonic kondor-trivedi.tex
```

The PDF is checked in; TeX intermediate files are ignored. If the Lean sources
change, update the permalink and declaration line ranges before rebuilding.

## Building and checking

The project pins Lean `v4.37.0` and Mathlib commit
`863b4fa6ef1ceaa4cc239a10006b71955bb73dcd`. The analytic modules use TauCeti tag `v4.37.0`
(resolved commit `8da081f38942c3b2b4930ac863f772106d6ef9d8`) for normalized Haar measure and the
Hilbert–Schmidt/integral-kernel correspondence; the existing Mathlib pin is retained.

```sh
lake build
lake env lean CompactGroupCNN.lean
```

No `sorry`, `admit`, or project-specific axioms are used.

## License

Apache License 2.0.
