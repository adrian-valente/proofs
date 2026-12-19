# Equivariance and convolution on groups in Lean

A Lean 4 + Mathlib formalization of selected parts of
*On the Generalization of Equivariance and Convolution in Neural Networks to the Action of Compact Groups*
by Risi Kondor and Shubhendu Trivedi (ICML 2018;
[arXiv:1802.03690](https://arxiv.org/abs/1802.03690)).

The project intentionally has several versions of the same ideas:

- **generic**: dependent network and layer definitions, independent of finite or compact groups;
- **finite**: readable scalar definitions using finite sums;
- **compact**: scalar definitions using Haar integrals and explicit invariance/integrability predicates.

## Read this first: proved versus specified

**A Lean `theorem` is proved. A `def ... : Prop` only states a proposition.**
In particular, a declaration named `forwardStatement` is a specification, not a proof.
The exception is `Finite.SingleLayer.ofFilter_forwardStatement`, which is explicitly listed
below as a proved theorem.

| Result | Finite single layer | Finite multilayer | Compact single layer | Compact multilayer |
|---|---|---|---|---|
| Definitions | Done, scalar | Done, scalar | Done, function-level Haar formulation | Done, function-level Haar formulation |
| Forward: convolution ⇒ equivariance | **Proved for `ofFilter`** | Statement only | Statement only | Statement only |
| Backward: equivariance ⇒ convolution | Not formalized | Not formalized | Not formalized | Not formalized |

The generic telescope supports different channel types at different layers. The concrete
finite and compact specializations in this step are nevertheless **scalar-valued**. Full
vector/matrix-valued convolution from the paper's Definition 7 is not yet formalized.

The compact files currently define the Haar-integral formula on ordinary functions and the
predicates needed to state the results. They are **not yet an `L²` development**, and they do
not include Peter–Weyl theory, quotient `L²` decompositions, or analytic kernel reconstruction.

## Directory and paper map

| File | Paper location | Contents | Status |
|---|---|---|---|
| `CompactGroupCNN/Core/Basic.lean` | §3.1–3.2, Definition 2 | Induced actions on functions, equivariance, pointwise maps, composition | **Proved definitions and lemmas** |
| `CompactGroupCNN/Network/Generic.lean` | §3, Definitions 1 and 3 | Generic single layers and dependent multilayer networks | Definitions and unproved statement propositions |
| `CompactGroupCNN/Finite/QuotientConvolution.lean` | §4, Definition 4/equation (8), Case III; Appendix C, Lemma 1; §5 forward proof | Coset lifts, finite quotient convolution, descent, linearity, single-layer equivariance | **Proved definitions and theorems** |
| `CompactGroupCNN/Finite/Fourier.lean` | §4.2, equations (13)–(14); Appendix D | Finite group convolution and matrix Fourier transform | **Proved group-case convolution theorem** |
| `CompactGroupCNN/Finite/SingleLayer.lean` | §5, Definition 5, scalar single-layer specialization | Arbitrary single-layer specification and concrete `ofFilter` version | **Proved for `ofFilter`**; arbitrary `forwardStatement` is only a specification |
| `CompactGroupCNN/Finite/Multilayer.lean` | §3, Definition 3; §5, Definition 5 and Theorem 1 | Finite scalar network telescope, filters, activations, convolutional predicate | Definitions and unproved `forwardStatement` |
| `CompactGroupCNN/Compact/Convolution.lean` | §1, equation (1); §4, equation (6) | Haar-integral convolution, bi-invariance, integrability | Definitions only |
| `CompactGroupCNN/Compact/SingleLayer.lean` | §5, scalar compact single-layer specialization | Compact layer, convolutional predicate, forward statement | Definitions and unproved `forwardStatement` |
| `CompactGroupCNN/Compact/Multilayer.lean` | §3, Definition 3; §5, Definition 5 and Theorem 1 | Compact scalar network telescope and convolutional predicate | Definitions and unproved `forwardStatement` |

## What is actually proved

### Generic actions and equivariance

`Core/Basic.lean` proves the basic laws for

```lean
inducedAction g f x = f (g⁻¹ • x)
```

including identity, multiplication, composition of equivariant maps, and preservation by
pointwise nonlinearities. These definitions and lemmas do not require finiteness or compactness.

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

`Finite/SingleLayer.lean` packages this as `SingleLayer.ofFilter`. The following are proved:

- `ofFilter_isConvolutional`;
- `ofFilter_forward`;
- `ofFilter_forwardStatement`.

The arbitrary-layer `SingleLayer.forwardStatement` remains a specification.

### Finite Fourier convolution

`Finite/Fourier.lean` proves, for finite `G`, complex-valued `f g : G → ℂ`, and a matrix
representation `ρ : G →* Matrix (Fin n) (Fin n) ℂ`,

```lean
fourierTransform ρ (groupConv f g) =
  fourierTransform ρ f * fourierTransform ρ g
```

This is Proposition 2/equation (14) **for functions on the group**, not yet for all quotient
combinations. Irreducibility is not needed for this algebraic identity.

## What the new definitions mean

### Generic single layers and network telescopes

`Network/Generic.lean` defines:

- `Layer`: a layer map `φ` and a pointwise nonlinearity `σ`;
- `Network`: indexed index spaces `X ℓ`, channel types `V ℓ`, group actions, layer maps, and
  nonlinearities;
- `Network.IsActivation`: the relation saying that `f` is a valid sequence of activations;
- `Network.LayerEquivariant`: equivariance of every layer map;
- `Network.ActivationEquivariant`: transformed inputs produce correspondingly transformed
  activations at every layer;
- `Network.forwardStatement`: the proposed generic multilayer forward theorem.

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

`ofFilters_isConvolutional` is proved. `forwardStatement` is only the intended multilayer
forward theorem and is not yet proved.

### Compact single and multilayer networks

`Compact/Convolution.lean` defines the scalar Haar-integral formula

```lean
convolution μ f χ u =
  ∫ v, f (QuotientGroup.mk (u * v⁻¹)) * χ v ∂μ
```

together with:

- `BiInvariant H K χ`: left-`H` and right-`K` invariance of the filter lift;
- `IntegrableConvolution μ f χ`: integrability at every output representative.

`Compact/SingleLayer.lean` and `Compact/Multilayer.lean` define arbitrary layer maps,
`ConvolutionalWith` for a specified filter, and the existential `IsConvolutional` predicate.
The convolution equation in `ConvolutionalWith` is required only for integrable inputs. Their
forward statements use `EquivariantOn` or `ActivationEquivariantOn`, with `IntegrableActivations`
for multilayer networks. Thus integrability is required only for the inputs and activation
sequences being transformed, **not for literally every function**. Normalized Haar measure and
compatible topological-group/Borel structures are also explicit. **No compact forward or backward
theorem is proved yet.**

## Conventions

- Left cosets use Mathlib's `G ⧸ H`. A function on `G` descends to this type when it is
  invariant under right multiplication by `H`.
- Double cosets use the relation `b = h * a * k` with `h : H` and `k : K`.
- Proved finite convolution theorems assume `[Fintype G]`; quotient convolution is generic over
  a commutative semiring, while the Fourier module uses `ℂ`.
- Compact definitions use a measure on `G`; forward statements additionally request a Haar
  probability measure and integrability of the relevant inputs or activation sequences.
  Quotient `L²` spaces and their measures are left for the analytic version.

## Next proof milestones

1. Prove the generic and finite multilayer forward statements by induction on the telescope.
2. Prove compact single-layer descent and forward equivariance using Haar invariance, then
   obtain compact multilayer forward by the same generic induction.
3. Prove the finite single-layer converse directly using delta functions and kernel invariance.
4. Add explicit layerwise hypotheses before attempting any multilayer converse.
5. Develop or import the quotient `L²` and Peter–Weyl infrastructure needed for a compact
   converse, including convergent double-coset kernel reconstruction.
6. Add the paper's vector/matrix-valued channels (Definition 7) to the concrete specializations.

## Building and checking

The project pins Lean `v4.37.0` and Mathlib commit
`863b4fa6ef1ceaa4cc239a10006b71955bb73dcd`.

```sh
lake build
lake env lean CompactGroupCNN.lean
```

No `sorry`, `admit`, or project-specific axioms are used. Statement propositions are definitions,
not unfinished proofs.

## License

Apache License 2.0.
