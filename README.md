# proofs

A collection of formalizations and proofs, one directory per project.

[`valente_lds_rnn_2022/`](valente_lds_rnn_2022/) — Lean 4 + Mathlib formalization of
**"Probing the Relationship Between Latent Linear Dynamical Systems and Low-Rank
Recurrent Neural Network Models"** by Adrian Valente, Srdjan Ostojic & Jonathan Pillow
(*Neural Computation* 34, 2022; [arXiv:2110.09804](https://arxiv.org/abs/2110.09804)).
It formalizes the exact correspondence between latent linear dynamical systems (LDS)
and low-rank linear RNNs: the RNN-to-LDS reduction and projector identities
(Section 4, Appendix C), the matched factorization and Kalman-gain characterization
of Markovianity (Section 3), a non-Markov counterexample (Figure 2a), and the
large-population asymptotics of the steady-state Kalman gain of Appendix B
(`KₙCₙ → I` a.s., with the random-matrix coercivity bound stated as an explicit
hypothesis).

[`kondor_trivedi_gcnn_2018/`](kondor_trivedi_gcnn_2018/) — Lean 4 + Mathlib formalization of
**"On the Generalization of Equivariance and Convolution in Neural Networks to the Action of Compact
Groups"** by Risi Kondor & Shubhendu Trivedi (*ICML 2018;
[arXiv:1802.03690](https://arxiv.org/abs/1802.03690)). It **proves** generic layer/network
induction (layer equivariance implies activation equivariance), the forward direction from
convolution to equivariance for finite scalar single-layer and multilayer networks, and the
function-level compact Haar-integral version with explicit integrability hypotheses. It also proves
finite quotient-convolution descent, compact normalized-Haar right invariance and
quotient descent, the finite group-case matrix Fourier convolution theorem, and finite
complex-linear single-layer converses using delta functions, including full layers with injective
pointwise activations and finite multilayer networks whose full layers are separately equivariant.
It also constructs a finite two-layer counterexample showing that end-to-end activation equivariance
does not imply convolutionality, even with linear preactivation maps and injective nonlinear
activations, unless separate full-layer equivariance or reachability hypotheses are added. It also
proves general finite converses using explicit intermediate reachability and, as a corollary, when
every full layer is surjective. Canonical activation sequences derive full-layer equivariance from
end-to-end equivariance. Noninjective-activation
and compact converse directions, as well as vector/matrix-valued channels, remain unformalized. See the
[project README](kondor_trivedi_gcnn_2018/README.md) for the file-by-file paper map and exact
proof status.

[`cybenko_approximation_1989/`](cybenko_approximation_1989/) — Lean 4 + Mathlib formalization of
**"Approximation by Superpositions of a Sigmoidal Function"** by George Cybenko
(*Mathematics of Control, Signals, and Systems* 2, 1989;
[DOI 10.1007/BF02551274](https://doi.org/10.1007/BF02551274)). It proves Lemma 1 and the
main Theorems 1–3: bounded measurable sigmoidal activations are discriminatory, continuous
sigmoidal activations have finite network sums uniformly dense in continuous functions on the
unit cube, and bounded measurable targets can be approximated on sets of arbitrarily large
measure. The development
includes custom Riesz–Kantorovich and signed Riesz representation infrastructure, a
Fourier-uniqueness proof of discriminativity, and an `L¹`-plus-Markov proof of the decision
approximation theorem. See the [project README](cybenko_approximation_1989/README.md) for the
module map and exact declarations.

[`hornik_approximation_1989/`](hornik_approximation_1989/) — Lean 4 + Mathlib formalization of
**"Multilayer Feedforward Networks are Universal Approximators"** by Kurt Hornik,
Maxwell Stinchcombe & Halbert White (*Neural Networks* 2, 1989; pp. 359–366).
It takes a completely different approach from Cybenko, using the **Stone–Weierstrass theorem**
instead of Hahn–Banach/Riesz representation. It proves Theorem 2.1 (ΣΠ networks with any
continuous nonconstant activation are uniformly dense on compacta), the `ρ_μ` metric convergence
equivalences (Lemma 2.1), uniform-to-`ρ_μ` convergence (Lemma 2.2), density of continuous
functions in measurable functions (Lemma A.1), Theorem 2.2 (ΣΠ networks are `ρ_μ`-dense in
measurable functions), and Theorem 2.5 (exact representation on finite point sets).
Theorems 2.3–2.4 (extending to squashing activations and Σ networks) are partially proved,
pending the approximation lemmas A.2–A.5. See the
[project README](hornik_approximation_1989/README.md) for the module map and proof status.

[`funahashi_nakamura_rnn_1993/`](funahashi_nakamura_rnn_1993/) — Lean 4 + Mathlib formalization of
**"Approximation of dynamical systems by continuous time recurrent neural networks"** by
Kazuyuki Funahashi & Yuichi Nakamura (*Neural Networks* 6(6), 1993; pp. 801–806).
It proves **Theorem 3'**: any finite-time trajectory of a C¹ dynamical system on a compact set
can be uniformly approximated by output units of a continuous-time RNN `du/dt = -(1/τ)u + W·σ(u)`.
The proof uses Hornik's universal approximation (Step D1), a block weight matrix embedding
into a pure RNN (Step D2), and Gronwall inequalities. Builds on the sibling
`hornik_approximation_1989/` project. See the
[project README](funahashi_nakamura_rnn_1993/README.md) for the module map and proof status.

## Skills

- [`lean-latex-companion`](skills/lean-latex-companion/SKILL.md) — create a
  rigorous, pedagogical LaTeX companion to a Lean formalization, with a compiled
  PDF, fixed-permalink declaration links, and explicit formalization scope.
  See the [Cybenko example](cybenko_approximation_1989/latex/) for a worked
  reference.
