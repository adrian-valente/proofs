# Formalizing "Probing the Relationship between Latent Linear Dynamical Systems and Low-Rank RNN Models" in Lean

A Lean 4 + Mathlib formalization of the core linear-algebra results of
*Probing the Relationship between Latent Linear Dynamical Systems and
Low-Rank Recurrent Neural Network Models* (Valente, Ostojic & Pillow,
*Neural Computation* 34, 2022) — paper:
[arXiv:2110.09804](https://arxiv.org/abs/2110.09804).

## Scope

The formalization covers the core of the paper: Sections 2–4, Appendix C, and
Appendix B (the large-population asymptotics of the steady-state Kalman gain).
For Appendix B, the random-matrix lower bound on `λ_min(CᵀC)` is imported as an
explicit coercivity hypothesis rather than derived from the i.i.d. hypothesis.

### `LdsRnn.Basic`

Parameter structures for both model classes:

- `LdsParams`: latent linear dynamical systems (A, C, Q, R, Σ0), eqs. (2.1)–(2.3);
- `RnnParams` (J = M Σ Mᵀ, C, N, Σ0), eqs. (2.4)–(2.6);
- the pseudo-inverse used throughout, with the basic identity
  `pinv M * M * pinv M = pinv M` for nonsingular `Mᵀ M`.

### `LdsRnn.RnnToLds` (Section 4, Appendix C)

The mapping from a low-rank linear RNN to a latent LDS:

- deterministic reduction (eqs. 4.2–4.4): the latent trajectory of the RNN
  satisfies an LDS recursion with latent dimension `d ≤ 2r`;
- the projector identities on `P = M Mᵀ` (`projC * projC = projC`, etc.);
- the noisy reduction (eqs. 4.6–4.7): the RNN's observable statistics match
  those of an LDS with `A_lat = Cᵀ J C`, noise covariances `Cᵀ P C` and
  `(1 − CCᵀ) P (1 − CCᵀ)`, including the noise decomposition of Appendix C;
- dimension bounds: a rank-`r` network admits an exact latent description
  with `r ≤ d ≤ 2r`.

### `LdsToRnn` (Section 3)

- Gaussian filtering recurrences: marginal covariance recursion (eq. 3.14),
  conditional means and covariances (eqs. 3.11–3.12);
- the matched factorization of the observable statistics (eq. 3.16), with
  latent dimension ≤ d;
- the stationarity fixed point of the RNN covariance;
- the Kalman-gain characterization of the Markov step (K C = I), including
  the rank-zero special case (eqs. 3.17, 3.18, A.13).

### `LdsRnn.Markov` (Section 3.1)

- the second-order Markov criterion for observed statistics
  (`K_{t+1} = K_{t+1,t} K_{t,t}⁻¹ K_{t,s}`);
- exact recurrences for the RNN covariance in the zero-noise case;
- the counterexample `lds_not_markov`: for the one-dimensional LDS with
  `A = 1/2`, `C = 1`, `Q = 3/4`, `R = 1`, `Σ0 = 1`, the observations satisfy
  `Cov(y_2, y_0) = 1/4 ≠ 1/8 = Cov(y_2, y_1) Var(y_1)⁻¹ Cov(y_1, y_0)`, so
  the LDS observations are not Markov and no low-rank linear RNN matches
  them exactly (Figure 2a of the paper).

### `LdsRnn/Asymptotic/` — Appendix B

The large-population limit of the steady-state Kalman gain, split into three modules
under `LdsRnn.Asymptotic`:

- **`KalmanGain`** — the deterministic core:
  - the steady-state Kalman gain of eq. (A.9), `K = V Cᵀ (CVCᵀ + R)⁻¹`;
  - eq. (B.1): in whitened coordinates `V = R = 1`, `K C = Cᵀ(1 + CCᵀ)⁻¹C`;
  - the exact identity `K C = 1 − (1 + CᵀC)⁻¹` (the quantitative shadow of the
    appendix's `K_t C = I + O(1/√n)`);
  - the quadratic-form bound `(1 + μ)⁻¹` for `X = (1 + CᵀC)⁻¹` under the coercivity
    hypothesis `∀ v, μ vᵀv ≤ (Cv)ᵀ(Cv)`, and the resulting asymptotic statements
    `KₙCₙ → I` (in quadratic form) as the coercivity constants `μₙ → ∞`.
- **`Whitening`** — the change-of-basis reduction: the gain transforms covariantly
  under a change of latent/observation bases (`K' = L K Bᵀ⁻¹`, `K'C'` conjugate to
  `KC`), and the Markovianity criterion `K C = I` is basis-independent, justifying
  the "without loss of generality" whitening. (Existence of whitening bases, which
  needs the spectral theorem, is not formalized.)
- **`Probabilistic`** — the probabilistic layer: the entrywise strong law for i.i.d.
  ensembles (via Mathlib's Etemadi-type strong LLN), and the a.s. versions of the
  asymptotic statements under an almost-sure coercivity hypothesis `μₙ → ∞`
  (a documented stand-in for the random-matrix bound `λ_min(CₙᵀCₙ) ≳ n`,
  cf. Wainwright, Thm 6.1).

## Building

Requires [Lean 4](https://lean-lang.org/) (toolchain `leanprover/lean4:v4.37.0`,
installed via `elan`) and [Mathlib](https://github.com/leanprover-community/mathlib4).
Mathlib is downloaded and prebuilt automatically by `lake` on the first build
(this is slow; expect on the order of an hour without a cache).

```sh
lake build
```

## LaTeX companion

A self-contained mathematical companion document is available in
[`latex/`](latex/). It explains the formalized definitions and theorems,
links each declaration to its exact Lean source at a fixed commit, and
records which parts of the paper are and are not formalized.

### Building the PDF

Requires [Tectonic](https://tectonic-typesetting.github.io/) (or any LaTeX
engine with `amsmath`, `mathtools`, `booktabs`, `tabularx`, `xstring`, and
`hyperref`):

```sh
cd latex
tectonic valente-lds-rnn.tex
```

The compiled PDF is committed as `latex/valente-lds-rnn.pdf`. All source
links in the document point to the fixed commit
`c84b36550fe76aeec295b98c5089fee7bf36d7fe`; regenerate the document after
pulling if the Lean sources have changed.

## License

Apache License 2.0.
