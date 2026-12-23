# What to read

## The short way

1. `ShearStability/Paper/Statements.lean` holds the 24 statements.
2. `ShearStability/Defs/All.lean` holds every definition that the statements use.
3. `CLAIM_MAP.tsv` gives for each compared result, and for some lemmas and steps, the Lean name, the class (`PROVED` or `PROVED IN ANOTHER FORM`) and a note on its form.

The other folders hold proofs: `Abstract/` for the energy method in two Hilbert spaces and Theorem 1, `Concrete/` for the flows and Theorems 2 and 3, `Mode/` for unique continuation at a wall (Theorem 2), `Existence/` for Leray–Hopf solutions, `Periods/` for Theorem 4, `Couette/`, `Poiseuille/` and parts of `Pipe/` for Proposition 1, `Numbers/` for Theorem 5, `Pipe/` for Theorem 6.

## What is proved

The general theorems are about the flows of Section 2 (`Admissible`: a smooth profile that is not constant, positive periods, no rotation in the pipe).

| Paper | Lean | Conditions |
| --- | --- | --- |
| Section 2, the energy method | `energy_method` | periodic channel or pipe |
| Section 2, existence of solutions (cited in the paper) | `leray_hopf_existence` | periodic channel or pipe, every positive viscosity |
| Theorem 1 | `thm_iff` | periodic channel or pipe |
| Theorem 2 | `thm_shear` | periodic, nonzero slope at a wall, `U'/2 - q` not identically zero |
| Theorem 2, pipe flow, plane Couette flow, plane Poiseuille flow | `thm_shear_pipe`, `thm_shear_couette`, `thm_shear_poiseuille` | all periods, for plane Couette flow `q ≠ 1/2` |
| Theorem 2, every flow without rotation in a periodic channel | `thm_shear_channel` | smooth profile, nonzero slope at a wall |
| Theorem 3 | `thm_rot` | all periods |
| Section 5, the meaning of `R*` | `least_energy_limit` | every flow of Section 2 |
| Theorem 4 | `thm_periods` | nonzero slope at a wall, `U'/2 - q` not identically zero, (H1) and (H2). All periods, and the infinite channel or pipe |
| Proposition 1 | `prop_H1_couette`, `prop_H1_poiseuille`, `prop_H1_pipe` | none |
| Theorem 4 for the three classical flows | `thm_periods_couette`, `thm_periods_poiseuille`, `thm_periods_pipe` | for plane Couette flow `q ≠ 1/2` |
| The bounds after Proposition 1 | `prop_H1_poiseuille_numbers`, `prop_H1_pipe_numbers` | none |
| Theorem 5 and the ratios of Table 2 | `thm_numbers`, `numbers_beyond_energy_limit` | no rotation, the four boxes, `0 < R ≤ R_c` |
| Theorem 6 and the ratios of Table 3 | `thm_pipe`, `pipe_beyond_energy_limit` | the five lengths, `0 < R ≤ R_c` |
| The field of Section 4 | `hand_field` | spanwise period a positive multiple of `4π/3`, `R > 0` |

## How the statements express the paper

- **Flows.** `ShearFlow` is a domain, a profile and a rotation number `q`. The four domains are the channel `|y| < 1` with the periods `Lx`, `Lz`, the pipe `y² + z² < 1` with the period `Lx`, and both without periods. `Admissible` collects the assumptions of Section 2: positive periods, a smooth profile up to the walls that is not constant, and no rotation in the pipe. In the pipe the profile is a function of `r²`, so pipe flow has the profile `s ↦ 1 - s`.
- **Coordinates.** All fields have Cartesian components, also in the pipe. So no condition at the axis is needed.
- **The spaces.** `spaceH` and `spaceV` are the closures of the smooth, divergence-free, periodic fields that vanish near the walls, in `L²` and in `H¹`. An element of `spaceV` is a pair: the field and its gradient. In the domains without periods the test fields have compact support.
- **Solutions.** `IsLerayHopf F ν u G` lists what the paper asks of a solution at `ν = 1/R`: values in `H` for all times, weakly continuous, locally bounded in `H`, locally square integrable with values in `V` (for almost every `t`, `G t` is the gradient of `u t`), strong convergence to the initial state, the equation tested with test fields between any two times, and the energy inequality from the time `0` and from almost every later time. The paper also names `∂ₜu ∈ L^{4/3}(V')` locally in time. This follows from the equation, so Lean does not ask for it.
- **Global stability.** `GloballyStable`: small disturbances stay small, and every solution tends to zero in the norm of `L²`. `globalLimit` is `R_G`, the supremum of the `R` below which the flow is globally stable at every Reynolds number. It is `⊤` if there is no such limit.
- **Linear stability.** `linearLimit` is `R_L`, defined in the same way with the spectrum of the linearized operator in the open left half plane.
- **The energy limit.** `criticalViscosity` is `ν_E`, the supremum of `-⟨U'u, v⟩ / ‖∇u‖²` over the nonzero fields of `V`, and `energyLimit` is its inverse `R_E`. `energy_method` proves for periodic domains that the supremum is positive and attained.
- **Wavevectors.** `waveViscosity k` is `n(k)`, the supremum of the same quotient over the nonzero complex fields with the wavevector `k`: `(a, b)` in the channel, `(a, m)` with an integer `m` in the pipe. `supViscosity` is `ν*`, `leastEnergyLimit` is `R* = 1/ν*`. `HypothesisH1` and `HypothesisH2` are (H1) and (H2). Simple means that the solutions of the critical equation with this wavevector are the multiples of one field.
- **The constants of Theorem 4.** `δ` and the rate are chosen before the periods, the Reynolds number and the solution. They depend on the profile, on `q` and on the kind of domain only.
- **Values that Lean fills in.** A supremum of real numbers that does not exist is `0` in Lean, and so are the integral of a function that is not integrable, the derivative of a function that is not differentiable, and a quotient by zero. For the flows of the theorems this does not happen: `energy_method` shows that `ν_E` is positive and attained in a periodic channel or pipe, and `least_energy_limit` shows that `ν*` is positive and that some choice of the periods has the energy limit `R* = 1/ν*`. The integrals in the statements exist: the fields are square integrable, the profile and its derivative are bounded, and the test fields and their gradients are bounded.
- **Tables.** `couetteTable` and `pipeTable` hold the periods and the values `R_c` of Tables 2 and 3.

## How the proofs fit together

- **An abstract layer (`Abstract/`).** `EnergySystem` has a space `H` of finite energy, a space `V` of finite dissipation, the forms of dissipation, production and the skew part, and the nonlinear term tested with test fields. Theorem 1 is proved there. `Concrete/System.lean` shows that every admissible flow with periods is such a system, with Poincaré's inequality, the compact embedding and Hopf's shifted profile (Lemma 3) proved for the channel and the pipe.
- **Theorem 1.** Just above the energy limit every solution enters a small ball (`Abstract/Ball.lean`). If no critical field is a neutral wave, a quadratic functional decreases in this ball (`Abstract/Functional.lean`, `Abstract/Decay.lean`). If one is, a functional grows and the laminar state is unstable (`Abstract/GrowthForm.lean`, `Abstract/Escape.lean`). Here solutions must exist (`Existence/`).
- **Existence (`Existence/`).** Galerkin approximations on spaces of finite dimension (`Step.lean`, `Sequence.lean`), a subsequence that converges weakly at every time (`Path.lean`), strong convergence in the mean by compactness (`Lions.lean`, `Strong.lean`), a limit with values in `V` (`Lift.lean`), and the limits of the equation and of the energy inequality (`Equation.lean`, `Energy.lean`).
- **Theorems 2 and 3.** A critical field that is an eigenvector of the skew part is split into Fourier modes. Its modes solve ordinary differential equations with zero data at a wall where the profile has a slope. So the modes that depend on `x` vanish, and all modes vanish if `U'/2 - q` is not identically zero (`Concrete/ModesChannel.lean`, `Concrete/ModesPipe.lean`).
- **Theorem 4 (`Periods/`).** The energy lost in one unit of time is bounded from below by a fixed part of the energy, place by place (`Periods/LocalLoss.lean`, `Periods/GlobalLoss.lean`, `Periods/Contraction.lean`). The local estimate is proved by contradiction and compactness.
- **Proposition 1.** The energy problem for one wavevector is a problem for two functions on `[-1, 1]` (`Couette/Reduction.lean`) or three functions on a radius (`Pipe/WaveMode.lean`). `Couette/Hypotheses.lean`, `Poiseuille/Hypotheses.lean` and `Pipe/Hypotheses.lean` join the parts.
- **Theorems 5 and 6.** `Numbers/Trap.lean` has the two steps (A) and (B) of the paper for an abstract system. The inequalities for single modes are proved by certificates, and `Numbers/Conclude.lean` and `Pipe/Cert/Length.lean` turn the certificates of one box into global stability.

## The certificates

An inequality `∫ Q(x, x') ≥ 0` for functions `x₁, ..., x_n` on an interval, with coefficients that are polynomials, follows if a polynomial matrix `P(y)` makes the form `Q + (xᵀ P x)'` nonnegative at every point. The functions vanish near the walls, so `P` may have a pole there. The matrix `P` has integer coefficients and was found by a numerical optimization. How it was found plays no role in the proof. The check divides the interval into pieces and tests on each piece that a matrix of integers is positive. It is written with operations on natural numbers only and is carried out by Lean's kernel (`by decide +kernel`, no compiled code). The soundness of the check is proved in `Numbers/Cert/`, `Pipe/Cert/` and `Poiseuille/Cert.lean`. The data are in `Numbers/Box/`, `Pipe/Data/` and `Poiseuille/Data/`. An interval of wave numbers needs two checks, one at each end.

## Where a proof takes another route

In these places other steps replace those of the paper, and the replaced steps are not formalized. The theorems are the same.

- **Theorem 1.** The paper uses the linear flow `E(t)` and a functional built from it (Lemmas 1 and 2, step 2 of the proof). The Lean proof uses finitely many test fields: a quadratic form on the space of critical fields that decreases along the skew part (`Abstract/Observability.lean`). It needs no semigroup and no perturbation theory. In place of Lemma 5 it shows directly that a neutral critical field gives a growing functional just above the energy limit.
- **Theorem 4.** The paper has one local functional that decreases for all times, and it uses (H2) once. The Lean proof shows by contradiction that a fixed part of the energy is lost in every unit of time. It does not use (H2). The condition stands in `thm_periods`, because the paper has it.
- **Theorems 5 and 6.** The paper reduces its inequalities to finite matrices and checks them in ball arithmetic. The Lean proof uses the certificates described above, with the functionals and the values `R_c` of the paper.
- **Proposition 1, plane Couette flow.** The paper compares three numbers. The Lean proof completes a square in the two functions of a wavevector, with simpler constants (`Couette/Pairs.lean`).
- **Proposition 1, plane Poiseuille flow.** The paper covers a rectangle of wavevectors by small squares and computes second derivatives. The Lean proof has a shorter argument (`Poiseuille/Pair.lean`). Write the field with its phase chosen such that the imaginary part of the normal velocity has mean zero. The energy form of a wavevector `(a, b)` is then bounded from below by the form of the wavevector `(0, κ)`, `κ² = a² + b²`, for the real part, which is nonnegative by the definition of `ν*`, plus an inequality for the rest that 11 certificates prove. So every critical wavevector has `a = 0`. The same certificates show that the maximum is simple.
- **Proposition 1, pipe flow.** The paper covers the wave numbers by 1,684 intervals and uses a subspace of codimension one given by a computed field. The Lean proof uses the subspace `∫ r v dr = 0` and one certificate for all `0 ≤ a ≤ 5/2` (`Pipe/Cert/Kernel.lean`).
- **Finitely many critical wavevectors.** The paper uses that a simple eigenvalue is an analytic function of the wave number. The Lean proof shows directly that the parameters with a kernel are isolated for an analytic family of nonnegative forms (`Couette/Family.lean`, `Abstract/JetFamily.lean`).

## What is not formalized

- The existence of Leray–Hopf solutions in the infinite channel and pipe. Theorem 4 says there that every solution decays.
- From the appendix on Proposition 1: that there are exactly two critical wavevectors for plane Couette flow and for plane Poiseuille flow and exactly four for pipe flow, that these maxima are nondegenerate, the bounds `20.60 < R* < 20.70` for plane Couette flow, and the paper's narrower ranges for the critical wavevectors, `13/8 ≤ |b| ≤ 5/2` for plane Poiseuille flow and `0.875 < |a| < 1.3125` for pipe flow. Theorem 4 does not need them.
- What the paper says beside Theorem 3 on rotating plane Couette flow: formula (24) for the limit of linear stability over fields that do not depend on `x`, with Figure 1, and the sentence on very narrow boxes. That the critical wavevectors of plane Couette flow have `a = 0` is proved in `Couette/Hypotheses.lean`, but it is not one of the compared statements.
- The decimals of Table 1, the decimals of `R_E` in Table 3, and the last column of Table 2. They are floating-point values in the paper as well. Lean proves the upper bounds for `R_E` that the ratios need: `20.7315` for the boxes of Table 2, and `82.88`, `81.545`, `81.634`, `81.545`, `81.591` for the lengths of Table 3.
- The energy identity behind the field of Section 4. Lean computes production minus dissipation of the field. That this number is the initial rate of change of its energy is not stated.
- The remarks of the paper, among them the one on a prescribed flux, and Section 7 on simulations.

## Checks

- `scripts/check.sh` compares the hashes of the statement files, scans the sources for open proofs, added axioms and unsafe constructs, builds everything, and compares Lean's axiom report for the declarations of `CLAIM_MAP.tsv` with `AUDIT.md`.
- `lake comparator` takes the 24 statements from a file with open proofs and checks with Lean's kernel and with independent checkers that the library proves exactly these statements from the three standard axioms.
- `lake env lean PrintAxioms.lean` prints the 24 statements and their axioms.

None of these checks can tell whether a statement says what the paper says. For that, compare `Paper/Statements.lean` and `Defs/All.lean` with the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
