# Finite-group equivariant convolution in Lean

A Lean 4 + Mathlib formalization of the finite-group core of
*On the Generalization of Equivariance and Convolution in Neural Networks to the Action of Compact Groups*
by Risi Kondor and Shubhendu Trivedi (ICML 2018;
[arXiv:1802.03690](https://arxiv.org/abs/1802.03690)).

## Scope

This project formalizes the algebraic sufficient direction for individual
convolutional layers, generic composition lemmas, and the finite-group Fourier
convolution theorem. It does not attempt the paper's compact-group necessity
theorem.

### `CompactGroupCNN.Basic`

- `inducedAction g f x = f (g⁻¹ • x)`, the paper's induced action `𝕋_g`;
- `Equivariant`, Definition 2;
- identity, multiplication, composition, and pointwise-nonlinearity lemmas.

### `CompactGroupCNN.Quotient`

- left cosets `G ⧸ H`, right cosets, and double cosets `H \ G / K`;
- lifts to `G` and their left/right invariance properties (Appendix C, Lemma 1);
- descent of a right-`K`-invariant function on `G` to `G ⧸ K`;
- `quotientConvolution`, Definition 4/equation (8), for `f : G ⧸ H → R` and a
  double-coset filter `χ : H \ G / K → R`;
- right-`K` invariance of the lifted convolution, hence a well-defined layer
  `quotientConvLayer : (G ⧸ H → R) → (G ⧸ K → R)` (Case III);
- `quotientConvLinearMap`, bundling the layer as an `R`-linear map;
- `quotientConvLayer_equivariant`, the single-layer forward direction of
  Theorem 1, and its extension through an arbitrary pointwise nonlinearity.

The quotient convolution sums over all of `G`, as in equation (8). The reduced
coset-representative formulas and their normalization factors in equations
(9)–(12) are not separately formalized.

### `CompactGroupCNN.Fourier`

- `groupConv`, equation (7), for complex-valued functions on a finite group;
- `fourierTransform ρ f = ∑ u, f u • ρ u` for a matrix representation
  `ρ : G →* Matrix (Fin n) (Fin n) ℂ`;
- `fourierTransform_groupConv`, Proposition 2/equation (14) for functions on
  the group:
  `fourierTransform ρ (groupConv f g) = fourierTransform ρ f * fourierTransform ρ g`.

## Conventions and limitations

All groups in the proved convolution theorems are finite (`[Fintype G]`). Left
cosets use Mathlib's `G ⧸ H`; a function on `G` descends to this type precisely
when it is invariant under right multiplication by `H`. Double cosets use the
relation `b = h * a * k` with `h : H` and `k : K`.

Quotient convolution is generic over a commutative semiring. The Fourier
module uses complex matrices, so scalar multiplication commutes with matrix
multiplication as required by the paper's transform convention.

Not yet formalized: vector-valued filters (Definition 7), Fourier sparsity
(Proposition 1), the reduced quotient-sum formulas, Haar integration for
continuous compact groups, and the necessity direction of Theorem 1. The
latter needs additional hypotheses and repairs: in particular, equivariance of
`σ ∘ φ` does not imply equivariance of `φ` for an arbitrary pointwise `σ`.

## Building

The project pins Lean `v4.37.0` and Mathlib commit
`863b4fa6ef1ceaa4cc239a10006b71955bb73dcd`, matching the repository's existing
Lean project.

```sh
lake build
```

No `sorry`, `admit`, or project-specific axioms are used.

## License

Apache License 2.0.
