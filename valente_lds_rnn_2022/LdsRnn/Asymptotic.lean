/-
Copyright (c) 2026. All rights reserved.
-/
import LdsRnn.Asymptotic.KalmanGain
import LdsRnn.Asymptotic.Whitening
import LdsRnn.Asymptotic.Probabilistic

/-!
# Appendix B: the large-population limit of the steady-state Kalman gain

This module collects the formalization of Appendix B of *Probing the Relationship
Between Latent Linear Dynamical Systems and Low-Rank Recurrent Neural Network
Models* (Valente, Ostojic & Pillow, Neural Computation 34, 2022):

* `LdsRnn.Asymptotic.KalmanGain` — the steady-state Kalman gain of eq. (A.9),
  eq. (B.1), the exact identity `K * C = 1 - (1 + CᵀC)⁻¹`, and the deterministic
  asymptotics `KₙCₙ → I` under uniform coercivity;
* `LdsRnn.Asymptotic.Whitening` — the change-of-basis covariance of the gain
  justifying the "without loss of generality" whitening reduction;
* `LdsRnn.Asymptotic.Probabilistic` — the entrywise strong law for i.i.d. ensembles
  and the almost-sure versions of the asymptotic statements.
-/
