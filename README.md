# proofs

A collection of formalizations and proofs, one directory per project.

## Cybenko (1989) — Universal approximation by sigmoidal networks

*"Approximation by Superpositions of a Sigmoidal Function"* — *Mathematics of Control, Signals, and Systems* 2, 1989 · [DOI 10.1007/BF02551274](https://doi.org/10.1007/BF02551274) · [`cybenko_approximation_1989/`](cybenko_approximation_1989/)

Proves that continuous sigmoidal activations yield finite network sums uniformly dense in continuous functions on the unit cube. The argument runs through Hahn–Banach and Riesz representation: sigmoidal functions are discriminatory (via Fourier uniqueness), and discriminativity forces density. Includes custom signed Riesz representation infrastructure and an `L¹`-plus-Markov proof of the decision approximation theorem.

## Funahashi & Nakamura (1993) — RNNs approximate dynamical systems

*"Approximation of dynamical systems by continuous time recurrent neural networks"* — *Neural Networks* 6(6), 1993, pp. 801–806 · [`funahashi_nakamura_rnn_1993/`](funahashi_nakamura_rnn_1993/)

Proves that any finite-time trajectory of a C¹ dynamical system on a compact set can be uniformly approximated by output units of a continuous-time RNN `du/dt = -(1/τ)u + W·σ(u)`. The proof chains Hornik's universal approximation (D1), a block weight matrix embedding into a pure RNN (D2), and Gronwall inequalities (D3). Builds on the sibling `hornik_approximation_1989/` project.

## Hornik, Stinchcombe & White (1989) — Universal approximation via Stone–Weierstrass

*"Multilayer Feedforward Networks are Universal Approximators"* — *Neural Networks* 2, 1989, pp. 359–366 · [`hornik_approximation_1989/`](hornik_approximation_1989/)

Takes a deliberately different route from Cybenko, using the **Stone–Weierstrass theorem** instead of Hahn–Banach. Proves that ΣΠ networks with any continuous nonconstant activation are uniformly dense on compacta and `ρ_μ`-dense in measurable functions. Theorems extending to squashing activations remain partially proved.

## Kondor & Trivedi (2018) — Group-equivariant convolutional networks

*"On the Generalization of Equivariance and Convolution in Neural Networks to the Action of Compact Groups"* — *ICML 2018* · [arXiv:1802.03690](https://arxiv.org/abs/1802.03690) · [`kondor_trivedi_gcnn_2018/`](kondor_trivedi_gcnn_2018/)

Proves that for compact groups, convolutional layers are equivariant and, under explicit reachability hypotheses, that equivariance conversely implies convolutionality. Develops finite-group Fourier convolution theorems and quotient-convolution descent, and constructs a two-layer counterexample showing that end-to-end activation equivariance alone does not imply convolutionality. See the [project README](kondor_trivedi_gcnn_2018/README.md) for the file-by-file proof map.

## Leshno, Lin, Pinkus & Schocken (1993) — Universal approximation iff nonpolynomial activation

*"Multilayer Feedforward Networks With a Nonpolynomial Activation Function Can Approximate Any Function"* — *Neural Networks* 6(6), 1993, pp. 861–867 · [DOI 10.1016/S0893-6080(05)80131-5](https://doi.org/10.1016/S0893-6080(05)80131-5) · [`leshno_nonpolynomial_1993/`](leshno_nonpolynomial_1993/)

Proves the if-and-only-if characterization: single-hidden-layer networks with activation `σ` are universal approximators exactly when `σ` is not a polynomial. Formalizes Step 1 (necessity, via finite-dimensionality of bounded-degree polynomial spaces), Step 3 (sufficiency for smooth `σ`, via difference quotients and Weierstrass), Step 2 (reduction from `ℝ^n` to `ℝ`, with ridge-function density as an explicit hypothesis), Step 4 for continuous `σ` (convolution Riemann sums), the Section 5 threshold counterexample (`sin` without threshold cannot approximate `cos`), and an **unconditional one-dimensional universal approximation theorem for ReLU** via the exact piecewise-linear representation in the ReLU basis (plus the ℝⁿ version via Step 2). Steps 5–7 (Baire category and distribution theory) remain future work. See the [project README](leshno_nonpolynomial_1993/README.md) for the file-by-file proof map.

## Valente, Ostojic & Pillow (2022) — Latent LDS and low-rank RNNs

*"Probing the Relationship Between Latent Linear Dynamical Systems and Low-Rank Recurrent Neural Network Models"* — *Neural Computation* 34, 2022 · [arXiv:2110.09804](https://arxiv.org/abs/2110.09804) · [`valente_lds_rnn_2022/`](valente_lds_rnn_2022/)

Formalizes the exact correspondence between latent linear dynamical systems (LDS) and low-rank linear RNNs. Proves the RNN-to-LDS reduction with projector identities, characterizes Markovianity via a matched factorization and Kalman-gain condition, gives a non-Markov counterexample, and establishes large-population asymptotics of the steady-state Kalman gain (`KₙCₙ → I` a.s.).

## Skills

- [`lean-latex-companion`](skills/lean-latex-companion/SKILL.md) — create a
  rigorous, pedagogical LaTeX companion to a Lean formalization, with a compiled
  PDF, fixed-permalink declaration links, and explicit formalization scope.
  See the [Cybenko example](cybenko_approximation_1989/latex/) for a worked
  reference.
