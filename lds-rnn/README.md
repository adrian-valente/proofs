# Formalizing "Probing the Relationship between Latent Linear Dynamical Systems and Low-Rank RNN Models" in Lean

A Lean 4 + Mathlib formalization of the core linear-algebra results of
*Probing the Relationship between Latent Linear Dynamical Systems and
Low-Rank Recurrent Neural Network Models* (Valente, Ostojic & Pillow,
*Neural Computation* 34, 2022).

## Scope

The formalization covers the deterministic linear-algebra core of the paper
(Section 2, Section 3.1, Section 4, and Appendix C). The probabilistic
asymptotics of Appendix B (large-population limits) are out of scope.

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

## Building

Requires [Lean 4](https://lean-lang.org/) (toolchain `leanprover/lean4:v4.37.0`,
installed via `elan`) and [Mathlib](https://github.com/leanprover-community/mathlib4).
Mathlib is downloaded and prebuilt automatically by `lake` on the first build
(this is slow; expect on the order of an hour without a cache).

```sh
lake build
```

## License

Apache License 2.0.
