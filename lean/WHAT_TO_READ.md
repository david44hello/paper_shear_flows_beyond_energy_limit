# What to read

## The short way

1. `ShearStability/Paper/Statements.lean` holds the 26 statements. The comparison covers 22 of them, including all seven main theorems and Proposition 1. The energy method, existence in periodic domains, the interpretation of `R*` and the check of the field in Remark 1 are proved in the library and audited separately.
2. `ShearStability/Defs/All.lean` holds every definition that the statements use.
3. `CLAIM_MAP.tsv` gives for each compared result, and for some lemmas and steps, the Lean name, the class (`PROVED` or `PROVED IN ANOTHER FORM`) and a note on its form.

The other folders hold proofs: `Abstract/` for the energy method in two Hilbert spaces and Theorem 1, `Concrete/` for the flows and Theorems 2 and 3, `Mode/` for unique continuation at a wall (Theorem 2), `Existence/` for Leray–Hopf solutions, `Near/` for Theorem 4, `Periods/` for Theorem 5, `Couette/`, `Poiseuille/` and parts of `Pipe/` for Proposition 1, `Numbers/` for Theorem 6, `Pipe/` for Theorem 7.

The numbers of theorems and sections are those of version 4 of the paper. Theorem 4 is new in version 3. The present Theorems 5, 6 and 7 are Theorems 4, 5 and 6 of versions 1 and 2.

## What is proved

The mean pressure gradient is prescribed. The physical interval of the profile is `[-1,1]` in the channel and `[0,1]` for the squared radius in the pipe. Smoothness and nonconstancy refer to these intervals. A periodic box has strictly positive periods throughout. In Theorem 5 a channel profile is used only on channels and a pipe profile only on pipes. All decay estimates are for `t ≥ 0`.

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
| Theorem 4 | `thm_nearhalf` | positive periods, every critical field independent of `x`, rotation number sufficiently close to `1/2` |
| Section 5, the meaning of `R*` | `least_energy_limit` | every flow of Section 2 |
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
- **Solutions.** `IsLerayHopf F ν u G` states the weak formulation used here for a solution at `ν = 1/R`: values in `H` for all times, weakly continuous, locally bounded in `H`, locally square integrable with values in `V` (for almost every `t`, `G t` is the gradient of `u t`), strong convergence to the initial state, the equation tested with test fields between any two times, and the energy inequality from the time `0` and from almost every later time. The Lean definition uses the integral equation tested against smooth, divergence-free fields that vanish near the walls. The paper tests against all of `V` and requires a time derivative locally in `L^{4/3}(V')`. The passage to this formulation by the usual Sobolev estimate and density is outside the formalization.
  To see why the two formulations agree, on each finite time interval interpolate the spatial norms of `u` between `L²` and `L⁶`. The square of its `L⁴` norm is bounded by a constant times `‖u‖₂^(1/2) ‖u‖_{H¹}^(3/2)`, which lies in `L^{4/3}` in time. This controls the norm of the nonlinear term in the dual of `V`. The linear terms already belong to `L²` in time with values in that dual. The identity on smooth tests thus extends by density and gives the indicated time derivative. Equality of stability limits in Theorems 1, 3 and 4 refers in Lean to the smooth-test formulation.
- **Global stability.** `GloballyStable`: small disturbances stay small, and every solution tends to zero in the norm of `L²`. `globalLimit` is `R_G`, the supremum of the `R` below which the flow is globally stable at every Reynolds number. It is `⊤` if there is no such limit.
- **Linear stability.** `linearLimit` is `R_L`, defined in the same way with the spectrum of the linearized operator in the open left half plane.
- **The energy limit.** `criticalViscosity` is `ν_E`, the supremum of `-⟨U'u, v⟩ / ‖∇u‖²` over the nonzero fields of `V`, and `energyLimit` is its inverse `R_E`. `energy_method` proves for admissible flows in periodic domains that the supremum is positive and attained.
- **Wavevectors.** `waveViscosity k` is `n(k)`, the supremum of the same quotient over the nonzero complex fields with the wavevector `k`: `(a, b)` in the channel, `(a, m)` with an integer `m` in the pipe. `supViscosity` is `ν*`, `leastEnergyLimit` is `R* = 1/ν*`. `HypothesisH1` is the condition (H): the maximum `ν*` is attained at finitely many wavevectors, none of them zero, and it is a simple eigenvalue at each of them. Simple means that the solutions of the critical equation with this wavevector are the multiples of one field.
- **The constants of Theorem 5.** `δ` and the rate are chosen before the periods, the Reynolds number and the solution. They depend on the profile, on `q` and on the kind of domain only.
- **Values that Lean fills in.** A supremum of real numbers that does not exist is `0` in Lean, and so are the integral of a function that is not integrable, the derivative of a function that is not differentiable, and a quotient by zero. The periodic domains in the stability theorems have positive periods. In Proposition 1 and in the bounds for `R*` after it, the period parameters can be arbitrary because they play no role. For admissible flows `energy_method` shows that `ν_E` is positive and attained in a periodic channel or pipe, and `least_energy_limit` shows that `ν*` is positive and that some choice of positive periods has the energy limit `R* = 1/ν*`. For every wavevector `k` the quotients in `n(k)` are bounded, by Poincaré's inequality. Bounded coefficients and Cauchy–Schwarz give spatial integrability for each smooth test. Over bounded time intervals the velocity is bounded in `H`, and its gradient is square integrable. These bounds give integrability in time for both the equation and the energy inequality. See `Concrete/Solutions.lean` and `Abstract/ChainRule.lean` for the periodic case.
- **Tables.** `couetteTable` and `pipeTable` hold the periods and the values `R_c` of Tables 2 and 3.

## How the proofs fit together

- **An abstract layer (`Abstract/`).** `EnergySystem` has a space `H` of finite energy, a space `V` of finite dissipation, the forms of dissipation, production and the skew part, and the nonlinear term tested with test fields. Theorem 1 is proved there. `Concrete/System.lean` shows that every admissible flow with periods is such a system, with Poincaré's inequality, the compact embedding and Hopf's shifted profile (Lemma 2) proved for the channel and the pipe.
- **Theorem 1.** Just above the energy limit every solution enters a small ball (Lemma 4 of the paper, `Abstract/Ball.lean`). If no critical field is a neutral wave, a quadratic functional decreases in this ball (`Abstract/Functional.lean`, `Abstract/Decay.lean`). If one is, a functional grows and the laminar state is unstable (`Abstract/GrowthForm.lean`, `Abstract/Escape.lean`). Here solutions must exist (`Existence/`).
- **Existence (`Existence/`).** Galerkin approximations on spaces of finite dimension (`Step.lean`, `Sequence.lean`), a subsequence that converges weakly at every time (`Path.lean`), strong convergence in the mean by compactness (`Lions.lean`, `Strong.lean`), a limit with values in `V` (`Lift.lean`), and the limits of the equation and of the energy inequality (`Equation.lean`, `Energy.lean`).
- **Theorems 2 and 3.** A critical field that is an eigenvector of the skew part is split into Fourier modes. Its modes solve ordinary differential equations with zero data at a wall where the profile has a slope. So the modes that depend on `x` vanish, and all modes vanish if `U'/2 - q` is not identically zero (`Concrete/ModesChannel.lean`, `Concrete/ModesPipe.lean`).
- **Theorem 4.** `Near/Main.lean` assembles both inequalities for both stability limits. The hypothesis concerns every critical field of one fixed periodic box. The energy form is independent of rotation, so one can test the hypothesis at `q = 1/2`. The radius of the neighborhood is chosen before `q`. For example, `Near/Example.lean` proves the hypothesis for spanwise period `1.2π` and every streamwise period in `(0,1/20]`.
- **Theorem 5 (`Periods/`).** In each window the disturbance during the middle half of a unit time interval is controlled by its distance from the critical family over the whole interval (`LocalLoss.lean`). The proof uses compactness. Integration over windows and the energy inequality give a fixed fractional reduction in the total energy from good starting times (`GlobalLoss.lean`, `Contraction.lean`).
- **Proposition 1.** The energy problem for one wavevector is a problem for two functions on `[-1, 1]` (`Couette/Reduction.lean`) or three functions on a radius (`Pipe/WaveMode.lean`). `Couette/Hypotheses.lean`, `Poiseuille/Hypotheses.lean` and `Pipe/Hypotheses.lean` join the parts. The upper bounds for `R*` come from trial fields (`Couette/Trial.lean`, `Poiseuille/Trial.lean`, `Pipe/BoxEnergy.lean`), the lower bounds from certificates (`Couette/Bounds.lean`, `Poiseuille/Bounds.lean`, `Pipe/Critical.lean`).
- **Theorems 6 and 7.** `Numbers/Trap.lean` has the two steps (A) and (B) of the paper for an abstract system. The inequalities for single modes are proved by certificates, and `Numbers/Conclude.lean` and `Pipe/Cert/Length.lean` turn the certificates of one box into global stability.

## The certificates

An inequality `∫ Q(x, x') ≥ 0` for functions `x₁, ..., x_n` on an interval, with coefficients that are polynomials, follows if a polynomial matrix `P(y)` makes the form `Q + (xᵀ P x)'` nonnegative at every point. The functions vanish near the walls, so `P` may have a pole there. In the radial certificates the transformed variables also vanish at the axis. This does not impose zero velocity there. The matrix `P` has integer coefficients and was found by a numerical optimization. How it was found plays no role in the proof. The check divides the interval into pieces and tests on each piece that a matrix of integers is positive. It is written with operations on natural numbers only and is carried out by Lean's kernel (`by decide +kernel`, no compiled code). The soundness of the check is proved in `Numbers/Cert/`, `Pipe/Cert/`, `Poiseuille/Cert.lean` and `Couette/Cert.lean`. The data are in `Numbers/Box/`, `Pipe/Data/`, `Poiseuille/Data/` and `Couette/Data/`. An interval of wave numbers needs two checks, one at each end.

## Where a proof takes another route

In these places other steps replace those of the paper, and the replaced steps are not formalized. The theorems are the same.

- **Theorem 1, the stable half.** The paper has one argument by contradiction over one unit of time (Lemma 3). The Lean proof has two steps: every solution enters a small ball (Lemma 4 of the paper), and in this ball a quadratic functional decreases. The functional uses finitely many test fields: a quadratic form on the space of critical fields that decreases along the skew part (`Abstract/Observability.lean`). For the unstable half both proofs have a functional that grows just above the energy limit (Appendix A of the paper, `Abstract/GrowthForm.lean`).
- **Theorem 4, the upper and lower bounds.** Write `P` for the average along the stream and `J` for its first velocity component, with the other two set to zero. Put `s = √(q/(1-q))`, `b = 2√(q(1-q))`. The proof adds `(s²-1) ‖Ju‖²` to the energy `‖u‖²`. The identity for this correction follows from an integral energy identity in a Hilbert triple, proved by regularization in `Near/Temam.lean`. The stress estimate follows from the fundamental theorem of calculus in each transverse direction and Cauchy–Schwarz in `Near/Slice.lean` and `Near/Stress.lean`. Only the product of two fluctuations does work on the correction, by `Near/Cancel.lean`.
  The linear part splits into the original form on `u-Pu` and the form at half rotation on `Pu+(s-1)Ju`, with viscosity `ν/b` and multiplier `b`. The first part has a uniform gap, since every critical field equals its mean. Above `b ν_E` these two parts absorb the nonlinear work inside a fixed small ball. The uniform version of Lemma 4 puts every solution in this ball eventually. At `b ν_E` the linearized operator has eigenvalue zero. For viscosities just below it, the proof transfers the growing quadratic functional from half rotation to the rescaled mean and subtracts the modified energy. A sufficiently small initial disturbance with positive functional cannot both remain small and tend to zero. This argument uses existence in the full periodic box. It does not require a separate construction of solutions independent of `x` or an eigenvector at each smaller viscosity. The proof establishes the equality of limits and does not claim instability for every larger Reynolds number.
- **Theorems 6 and 7.** The paper reduces its inequalities to finite matrices and checks them in ball arithmetic. The Lean proof uses the same types of shifted and weighted energy functionals and proves the same values of `R_c`. Some auxiliary profiles, coefficients and trial fields differ. The certificates described above replace the matrix computations.
- **Proposition 1, plane Couette flow.** Both proofs are by hand and complete squares, with different constants (`Couette/Pairs.lean`).
- **Proposition 1, plane Poiseuille flow.** The argument is that of the paper: the phase of the field is chosen such that the imaginary part of the normal velocity has mean zero, and one inequality with the single parameter `κ` is left (Lemma 8 of the paper, `Poiseuille/Pair.lean`). For `κ ≤ 17/2` the paper proves strict positivity with finite matrices in exact fractions. Lean proves nonnegativity on the test class with 11 certificates. The strict gap needed for Proposition 1 follows using `ν* > 1/50` in `exists_gap_oblique`.
- **Proposition 1, pipe flow.** The paper tests finite matrices in exact fractions and uses the linear condition `∫ r³ v dr = 0`. The Lean proof uses the condition `∫ r v dr = 0` and one certificate for all `0 ≤ a ≤ 5/2` (`Pipe/Cert/Kernel.lean`).
- **The lower bounds for `R*`.** The paper tests finite matrices in exact fractions, Lean uses certificates.
- **Finitely many critical wavevectors.** The paper uses that a simple eigenvalue is an analytic function of the wave number. The Lean proof shows directly that only finitely many parameters have a kernel, for an analytic family of nonnegative forms that is coercive on the kernel of one functional, and coercive for small and for large parameters (`Couette/Family.lean`, `Abstract/JetFamily.lean`).

## What is not formalized

- The extension to profiles with zero slope at the walls in Appendix A.5, and the paragraph on other periods in Section 6.
- The additional claims after Theorem 4 about the boxes of Table 2, multiples of a critical spanwise period and separate decay rates for fluctuations and the mean. The proof concerns the equality of the two limits near half rotation. It does not assert the separate instability claim for the full interval `0 < q < 1` in Appendix A.4.
- The standard identifications of the spaces and weak formulations described above.
- The existence of Leray–Hopf solutions in the infinite channel and pipe. Theorem 5 says there that every solution decays.
- What the paper says beside Theorem 3 on rotating plane Couette flow: formula (23) for the limit of linear stability over fields that do not depend on `x`, with Figure 2, and the sentence on very narrow boxes.
- The decimals of Table 1, and that there are no other critical wavevectors than the ones that it lists. Lean proves that there are finitely many, with `a = 0` in the plane flows and `m = ±1` in the pipe.
- The lower bound at `R = 20.731` and the exclusion of nonzero streamwise wavenumbers for the four boxes of Table 2 are proved in the paper and lie outside the formalization. The computed critical wavenumbers and the last column of Table 2, the rounded values of `R_E` in Table 3 and the value `91.04` for pipe fields with two turns around the axis are also omitted. The library proves the upper bounds needed for the ratios, namely `20.7315` for Table 2 and `82.88`, `81.545`, `81.634`, `81.545`, `81.591` for Table 3.
- The additional linear instability and escape assertions near Theorem 1, and the full strict form of the auxiliary inequality in Lemma 8.
- The first sentence of Lemma 1: that the critical fields are smooth up to the walls and that their average over the homogeneous directions is zero.
- The energy identity behind the field that can be checked by hand (Remark 1). Lean computes production minus dissipation of the field. That this number is the initial rate of change of its mean kinetic energy is not stated.
- The explicit size of the ball in Lemma 4 of the paper. Lean proves that for every small ball there is a range just above the energy limit, which depends on the ball, where every solution enters it.
- Remarks 2 to 5 of the paper, among them the ones on one rate of decay for all sizes in a given box (Remark 3) and on a prescribed flux (Remark 4), and Section 7 on simulations.

## Checks

- `scripts/check.sh` compares the hashes of the statement files, scans the sources for open proofs, added axioms and unsafe constructs, builds everything, and compares Lean's axiom report for the declarations of `CLAIM_MAP.tsv` with `AUDIT.md`.
- `lake comparator` takes the 22 selected statements from a file with open proofs and checks with Lean's kernel and with independent checkers that the library proves exactly these statements from the three standard axioms.
- `lake env lean PrintAxioms.lean` prints the 26 statements and the example for Theorem 4 with their axioms.

The comments in the library are short. They name the idea of a lemma and not every hypothesis. What is proved is the Lean statement below the comment.

None of these checks can tell whether a statement says what the paper says. For that, compare `Paper/Statements.lean` and `Defs/All.lean` with the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
