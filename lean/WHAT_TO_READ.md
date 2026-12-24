# What to read

## The short way

1. `ShearStability/Paper/Statements.lean` holds the 25 statements.
2. `ShearStability/Defs/All.lean` holds every definition that the statements use.
3. `CLAIM_MAP.tsv` gives for each compared result, and for some lemmas and steps, the Lean name, the class (`PROVED` or `PROVED IN ANOTHER FORM`) and a note on its form.

The other folders hold proofs: `Abstract/` for the energy method in two Hilbert spaces and Theorem 1, `Concrete/` for the flows and Theorems 2 and 3, `Mode/` for unique continuation at a wall (Theorem 2), `Existence/` for Leray–Hopf solutions, `Periods/` for Theorem 5, `Couette/`, `Poiseuille/` and parts of `Pipe/` for Proposition 1, `Numbers/` for Theorem 6, `Pipe/` for Theorem 7.

The numbers of theorems and sections are those of version 3 of the paper. Theorem 4 is new in version 3. The present Theorems 5, 6 and 7 are Theorems 4, 5 and 6 of versions 1 and 2.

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
| Theorem 4 | not formalized | see below |
| Theorem 5 | `thm_periods` | nonzero slope at a wall, `U'/2 - q` not identically zero, and the condition (H). All periods, and the infinite channel or pipe |
| Proposition 1 | `prop_H1_couette`, `prop_H1_poiseuille`, `prop_H1_pipe` | none |
| Theorem 5 for the three classical flows | `thm_periods_couette`, `thm_periods_poiseuille`, `thm_periods_pipe` | for plane Couette flow `q ≠ 1/2` |
| The bounds after Proposition 1 | `prop_H1_couette_numbers`, `prop_H1_poiseuille_numbers`, `prop_H1_pipe_numbers` | none |
| Theorem 6 and lower bounds for the ratios of Table 2 | `thm_numbers`, `numbers_beyond_energy_limit` | no rotation, the four boxes, `0 < R ≤ R_c` |
| Theorem 7 and lower bounds for the ratios of Table 3 | `thm_pipe`, `pipe_beyond_energy_limit` | the five lengths, `0 < R ≤ R_c` |
| The field that can be checked by hand (Remark 1, Section 2) | `hand_field` | spanwise period a positive multiple of `4π/3`, `R > 0` |

## How the statements express the paper

- **Flows.** `ShearFlow` is a domain, a profile and a rotation number `q`. The four domains are the channel `|y| < 1` with the periods `Lx`, `Lz`, the pipe `y² + z² < 1` with the period `Lx`, and both without periods. `Admissible` collects the assumptions of Section 2: positive periods, a smooth profile up to the walls that is not constant, and no rotation in the pipe. In the pipe the profile is a function of `r²`, so pipe flow has the profile `s ↦ 1 - s`. Plane Couette flow is `U = y`, plane Poiseuille flow `U = 1 - y²`, and `R = 1/ν`. Rotation adds the force `q (v, -u, 0)` to the equation of the disturbance `(u, v, w)`.
- **Coordinates.** All fields have Cartesian components, also in the pipe. So no condition at the axis is needed.
- **The spaces.** `spaceH` and `spaceV` are the closures of the smooth, divergence-free, periodic fields that vanish near the walls, in `L²` and in `H¹`. An element of `spaceV` is a pair: the field and its gradient. In the domains without periods the test fields have compact support.
- **Solutions.** `IsLerayHopf F ν u G` lists what the paper asks of a solution at `ν = 1/R`: values in `H` for all times, weakly continuous, locally bounded in `H`, locally square integrable with values in `V` (for almost every `t`, `G t` is the gradient of `u t`), strong convergence to the initial state, the equation tested with test fields between any two times, and the energy inequality from the time `0` and from almost every later time. The paper also names `∂ₜu ∈ L^{4/3}(V')` locally in time. This follows from the equation by a known estimate, which is not proved in Lean, so Lean does not ask for it.
- **Global stability.** `GloballyStable`: small disturbances stay small, and every solution tends to zero in the norm of `L²`. `globalLimit` is `R_G`, the supremum of the `R` below which the flow is globally stable at every Reynolds number. It is `⊤` if there is no such limit.
- **Linear stability.** `linearLimit` is `R_L`, defined in the same way with the spectrum of the linearized operator in the open left half plane.
- **The energy limit.** `criticalViscosity` is `ν_E`, the supremum of `-⟨U'u, v⟩ / ‖∇u‖²` over the nonzero fields of `V`, and `energyLimit` is its inverse `R_E`. `energy_method` proves for admissible flows in periodic domains that the supremum is positive and attained.
- **Wavevectors.** `waveViscosity k` is `n(k)`, the supremum of the same quotient over the nonzero complex fields with the wavevector `k`: `(a, b)` in the channel, `(a, m)` with an integer `m` in the pipe. `supViscosity` is `ν*`, `leastEnergyLimit` is `R* = 1/ν*`. `HypothesisH1` is the condition (H): the maximum `ν*` is attained at finitely many wavevectors, none of them zero, and it is a simple eigenvalue at each of them. Simple means that the solutions of the critical equation with this wavevector are the multiples of one field.
- **The constants of Theorem 5.** `δ` and the rate are chosen before the periods, the Reynolds number and the solution. They depend on the profile, on `q` and on the kind of domain only.
- **Values that Lean fills in.** A supremum of real numbers that does not exist is `0` in Lean, and so are the integral of a function that is not integrable, the derivative of a function that is not differentiable, and a quotient by zero. All periods in the theorems are positive. Only in Proposition 1 and in the bounds for `R*` after it they are arbitrary, because they play no role there. For admissible flows `energy_method` shows that `ν_E` is positive and attained in a periodic channel or pipe, and `least_energy_limit` shows that `ν*` is positive and that some choice of positive periods has the energy limit `R* = 1/ν*`. For every wavevector `k` the quotients in `n(k)` are bounded, by Poincaré's inequality. The integrals in the statements exist: the fields are square integrable, the profile and its derivative are bounded, and the test fields and their gradients are bounded.
- **Tables.** `couetteTable` and `pipeTable` hold the periods and the values `R_c` of Tables 2 and 3.

## How the proofs fit together

- **An abstract layer (`Abstract/`).** `EnergySystem` has a space `H` of finite energy, a space `V` of finite dissipation, the forms of dissipation, production and the skew part, and the nonlinear term tested with test fields. Theorem 1 is proved there. `Concrete/System.lean` shows that every admissible flow with periods is such a system, with Poincaré's inequality, the compact embedding and Hopf's shifted profile (Lemma 2) proved for the channel and the pipe.
- **Theorem 1.** Just above the energy limit every solution enters a small ball (Lemma 4 of the paper, `Abstract/Ball.lean`). If no critical field is a neutral wave, a quadratic functional decreases in this ball (`Abstract/Functional.lean`, `Abstract/Decay.lean`). If one is, a functional grows and the laminar state is unstable (`Abstract/GrowthForm.lean`, `Abstract/Escape.lean`). Here solutions must exist (`Existence/`).
- **Existence (`Existence/`).** Galerkin approximations on spaces of finite dimension (`Step.lean`, `Sequence.lean`), a subsequence that converges weakly at every time (`Path.lean`), strong convergence in the mean by compactness (`Lions.lean`, `Strong.lean`), a limit with values in `V` (`Lift.lean`), and the limits of the equation and of the energy inequality (`Equation.lean`, `Energy.lean`).
- **Theorems 2 and 3.** A critical field that is an eigenvector of the skew part is split into Fourier modes. Its modes solve ordinary differential equations with zero data at a wall where the profile has a slope. So the modes that depend on `x` vanish, and all modes vanish if `U'/2 - q` is not identically zero (`Concrete/ModesChannel.lean`, `Concrete/ModesPipe.lean`).
- **Theorem 5 (`Periods/`).** The energy lost in one unit of time is bounded from below by a fixed part of the energy, place by place (`Periods/LocalLoss.lean`, `Periods/GlobalLoss.lean`, `Periods/Contraction.lean`). The local estimate is proved by contradiction and compactness.
- **Proposition 1.** The energy problem for one wavevector is a problem for two functions on `[-1, 1]` (`Couette/Reduction.lean`) or three functions on a radius (`Pipe/WaveMode.lean`). `Couette/Hypotheses.lean`, `Poiseuille/Hypotheses.lean` and `Pipe/Hypotheses.lean` join the parts. The upper bounds for `R*` come from trial fields (`Couette/Trial.lean`, `Poiseuille/Trial.lean`, `Pipe/BoxEnergy.lean`), the lower bounds from certificates (`Couette/Bounds.lean`, `Poiseuille/Bounds.lean`, `Pipe/Critical.lean`).
- **Theorems 6 and 7.** `Numbers/Trap.lean` has the two steps (A) and (B) of the paper for an abstract system. The inequalities for single modes are proved by certificates, and `Numbers/Conclude.lean` and `Pipe/Cert/Length.lean` turn the certificates of one box into global stability.

## The certificates

An inequality `∫ Q(x, x') ≥ 0` for functions `x₁, ..., x_n` on an interval, with coefficients that are polynomials, follows if a polynomial matrix `P(y)` makes the form `Q + (xᵀ P x)'` nonnegative at every point. The functions vanish near the walls, so `P` may have a pole there. On a radius they also vanish at the axis. The matrix `P` has integer coefficients and was found by a numerical optimization. How it was found plays no role in the proof. The check divides the interval into pieces and tests on each piece that a matrix of integers is positive. It is written with operations on natural numbers only and is carried out by Lean's kernel (`by decide +kernel`, no compiled code). The soundness of the check is proved in `Numbers/Cert/`, `Pipe/Cert/`, `Poiseuille/Cert.lean` and `Couette/Cert.lean`. The data are in `Numbers/Box/`, `Pipe/Data/`, `Poiseuille/Data/` and `Couette/Data/`. An interval of wave numbers needs two checks, one at each end.

## Where a proof takes another route

In these places other steps replace those of the paper, and the replaced steps are not formalized. The theorems are the same.

- **Theorem 1, the stable half.** The paper has one argument by contradiction over one unit of time (Lemma 3). The Lean proof has two steps: every solution enters a small ball (Lemma 4 of the paper), and in this ball a quadratic functional decreases. The functional uses finitely many test fields: a quadratic form on the space of critical fields that decreases along the skew part (`Abstract/Observability.lean`). For the unstable half both proofs have a functional that grows just above the energy limit (Appendix A of the paper, `Abstract/GrowthForm.lean`).
- **Theorems 6 and 7.** The paper reduces its inequalities to finite matrices and checks them in ball arithmetic. The Lean proof uses the certificates described above, with the functionals and the values `R_c` of the paper.
- **Proposition 1, plane Couette flow.** Both proofs are by hand and complete squares, with different constants (`Couette/Pairs.lean`).
- **Proposition 1, plane Poiseuille flow.** The argument is that of the paper: the phase of the field is chosen such that the imaginary part of the normal velocity has mean zero, and one inequality with the single parameter `κ` is left (Lemma 8 of the paper, `Poiseuille/Pair.lean`). The paper proves it for `κ ≤ 17/2` with finite matrices in exact fractions, Lean with 11 certificates.
- **Proposition 1, pipe flow.** The paper tests finite matrices in exact fractions and uses the linear condition `∫ r³ v dr = 0`. The Lean proof uses the condition `∫ r v dr = 0` and one certificate for all `0 ≤ a ≤ 5/2` (`Pipe/Cert/Kernel.lean`).
- **The lower bounds for `R*`.** The paper tests finite matrices in exact fractions, Lean uses certificates.
- **Finitely many critical wavevectors.** The paper uses that a simple eigenvalue is an analytic function of the wave number. The Lean proof shows directly that only finitely many parameters have a kernel, for an analytic family of nonnegative forms that is coercive on the kernel of one functional, and coercive for small and for large parameters (`Couette/Family.lean`, `Abstract/JetFamily.lean`).

## What is not formalized

- The existence of Leray–Hopf solutions in the infinite channel and pipe. Theorem 5 says there that every solution decays.
- Theorem 4: for rotating plane Couette flow near `q = 1/2`, if no critical field varies along the stream, the global limit is the linear limit.
- What the paper says beside Theorem 3 on rotating plane Couette flow: formula (23) for the limit of linear stability over fields that do not depend on `x`, with Figure 2, and the sentence on very narrow boxes.
- The decimals of Table 1, and that there are no other critical wavevectors than the ones that it lists. Lean proves that there are finitely many, with `a = 0` in the plane flows and `m = ±1` in the pipe.
- The value `R_E ≈ 20.731` of the four boxes in Table 2 and the wavenumbers where it is attained, the decimals of `R_E` in Table 3, the last column of Table 2, and the energy limit `91.04` of the pipe fields with two turns around the axis. They are floating-point values in the paper as well. Lean proves the upper bounds for `R_E` that the ratios need: `20.7315` for the boxes of Table 2, and `82.88`, `81.545`, `81.634`, `81.545`, `81.591` for the lengths of Table 3.
- The first sentence of Lemma 1: that the critical fields are smooth up to the walls and that their average over the homogeneous directions is zero.
- The energy identity behind the field that can be checked by hand (Remark 1). Lean computes production minus dissipation of the field. That this number is the initial rate of change of its mean kinetic energy is not stated.
- The explicit size of the ball in Lemma 4 of the paper. Lean proves that for every small ball there is a range just above the energy limit, which depends on the ball, where every solution enters it.
- Remarks 2 to 5 of the paper, among them the ones on one rate of decay for all sizes in a given box (Remark 3) and on a prescribed flux (Remark 4), and Section 7 on simulations.

## Checks

- `scripts/check.sh` compares the hashes of the statement files, scans the sources for open proofs, added axioms and unsafe constructs, builds everything, and compares Lean's axiom report for the declarations of `CLAIM_MAP.tsv` with `AUDIT.md`.
- `lake comparator` takes the 25 statements from a file with open proofs and checks with Lean's kernel and with independent checkers that the library proves exactly these statements from the three standard axioms.
- `lake env lean PrintAxioms.lean` prints the 25 statements and their axioms.

The comments in the library are short. They name the idea of a lemma and not every hypothesis. What is proved is the Lean statement below the comment.

None of these checks can tell whether a statement says what the paper says. For that, compare `Paper/Statements.lean` and `Defs/All.lean` with the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
