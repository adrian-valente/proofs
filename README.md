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
