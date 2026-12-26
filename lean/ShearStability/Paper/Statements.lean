-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Defs.All
public import ShearStability.Couette.Hypotheses
public import ShearStability.Existence.LerayHopf
public import ShearStability.Numbers.EnergyBound
public import ShearStability.Numbers.Box.BoxA
public import ShearStability.Numbers.Box.BoxB
public import ShearStability.Numbers.Box.BoxC
public import ShearStability.Numbers.Box.BoxD
public import ShearStability.Paper.HandField
public import ShearStability.Paper.TheoremOne
public import ShearStability.Paper.TheoremTwo
public import ShearStability.Near.Main
public import ShearStability.Near.Example
public import ShearStability.Periods.Least
public import ShearStability.Periods.Main
public import ShearStability.Pipe.BoxEnergy
public import ShearStability.Pipe.Hypotheses
public import ShearStability.Poiseuille.Hypotheses
public import ShearStability.Pipe.Data.L126.Main
public import ShearStability.Pipe.Data.L314.Main
public import ShearStability.Pipe.Data.L503.Main
public import ShearStability.Pipe.Data.L628.Main
public import ShearStability.Pipe.Data.L1005.Main
public import Mathlib.MeasureTheory.Integral.Average

/-!
# The statements of Theorems 1 to 7, of Proposition 1, and of the facts of Sections 2, 4, 5 and 6 that go with them

The numbers are those of version 4 of the paper. All periods are positive, except in Proposition 1 and in the bounds for `R^*` after it, where they play no role.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set
open scoped ContDiff

/-- **Existence of solutions** (cited in the paper). For every flow of Section 2 (`ShearFlow.Admissible`) in a periodic channel or pipe, every initial
state in `H` has a Leray-Hopf solution for all times, at every viscosity `ν > 0`. -/
theorem leray_hopf_existence (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) (ν : ℝ) (hν : 0 < ν) :
    F.LerayHopfExistence ν :=
  F.lerayHopfExistence hF hper hν

/-- **Theorem 1.** For every flow of Section 2 in a periodic channel or pipe: `R_G = R_E` if and only if `R_L = R_E`, and
`R_L = R_E` if and only if `K` contains an eigenvector of `A`. -/
theorem thm_iff (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) :
    (F.globalLimit = F.energyLimit ↔ F.linearLimit = F.energyLimit) ∧
      (F.linearLimit = F.energyLimit ↔ F.HasCriticalEigenvector) :=
  thm_iff_proof F hF hper fun ν hν => leray_hopf_existence F hF hper ν hν

/-- The energy method, for every flow of Section 2 in a periodic channel or pipe: `ν_E` is positive and attained, `G_ν(u) ≥ (ν - ν_E) ‖∇u‖²` on `V`, the
critical fields form a linear space of finite dimension, and `R_E ≤ R_G` and `R_E ≤ R_L`. -/
theorem energy_method (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) :
    0 < F.criticalViscosity ∧ (∃ w ∈ F.criticalFields, w ≠ 0) ∧
      (∀ ν, ∀ w ∈ spaceV F.domain, (ν - F.criticalViscosity) * ‖w.snd‖ ^ 2 ≤ F.energyForm ν w) ∧
      (∃ K : Submodule ℝ (Pair F.domain), (K : Set (Pair F.domain)) = F.criticalFields ∧ FiniteDimensional ℝ K) ∧
      (F.energyLimit : EReal) ≤ F.globalLimit ∧ (F.energyLimit : EReal) ≤ F.linearLimit :=
  energy_method_proof F hF hper

/-- **Theorem 2.** Take a flow of Section 2 in a periodic channel or pipe. If `U' ≠ 0` at one wall at least and `U'/2 - q` is not identically zero, then
`R_G > R_E`, for every choice of the periods. -/
theorem thm_shear (F : ShearFlow) (hF : F.Admissible) (hper : F.domain.IsPeriodic) (hwall : F.ShearAtWall)
    (htilt : F.TiltNonzero) : (F.energyLimit : EReal) < F.globalLimit :=
  thm_shear_proof F hF hper hwall htilt

/-- Theorem 2 for pipe flow. -/
theorem thm_shear_pipe (Lx : ℝ) (hLx : 0 < Lx) :
    ((pipeFlow Lx).energyLimit : EReal) < (pipeFlow Lx).globalLimit :=
  thm_shear_pipe_proof Lx hLx

/-- Theorem 2 for plane Couette flow at every rotation number `q ≠ 1/2`. -/
theorem thm_shear_couette (Lx Lz q : ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz) (hq : q ≠ 1 / 2) :
    ((couette Lx Lz q).energyLimit : EReal) < (couette Lx Lz q).globalLimit :=
  thm_shear_couette_proof Lx Lz q hLx hLz hq

/-- Theorem 2 for plane Poiseuille flow, at every rotation number. -/
theorem thm_shear_poiseuille (Lx Lz q : ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz) :
    ((poiseuille Lx Lz q).energyLimit : EReal) < (poiseuille Lx Lz q).globalLimit :=
  thm_shear_poiseuille_proof Lx Lz q hLx hLz

/-- Theorem 2 for every flow without rotation in a periodic channel whose profile is smooth on `[-1, 1]` and has a nonzero slope at a wall. -/
theorem thm_shear_channel (Lx Lz : ℝ) (U : ℝ → ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz)
    (hU : ContDiffOn ℝ ∞ U (Icc (-1) 1))
    (hwall : derivWithin U (Icc (-1) 1) (-1) ≠ 0 ∨ derivWithin U (Icc (-1) 1) 1 ≠ 0) :
    ((⟨.channel Lx Lz, U, 0⟩ : ShearFlow).energyLimit : EReal) <
      (⟨.channel Lx Lz, U, 0⟩ : ShearFlow).globalLimit :=
  thm_shear_channel_proof Lx Lz U hLx hLz hU hwall

/-- **Theorem 3.** Rotating plane Couette flow with any positive periods. For `q ≠ 1/2`, `R_G > R_E`. For `q = 1/2`, `R_G = R_E` if and only if `K`
contains a nonzero field that does not depend on `x`. -/
theorem thm_rot (Lx Lz : ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz) :
    (∀ q ≠ 1 / 2, ((couette Lx Lz q).energyLimit : EReal) < (couette Lx Lz q).globalLimit) ∧
      ((couette Lx Lz (1 / 2)).globalLimit = (couette Lx Lz (1 / 2)).energyLimit ↔
        ∃ w ∈ (couette Lx Lz (1 / 2)).criticalFields, w ≠ 0 ∧ (couette Lx Lz (1 / 2)).StreamwiseIndependent w) :=
  ⟨(thm_rot_proof Lx Lz hLx hLz).1, (thm_rot_proof Lx Lz hLx hLz).2 fun ν hν =>
    leray_hopf_existence _ (couette_admissible hLx hLz (1 / 2)) trivial ν hν⟩

/-- **Theorem 4.** In a plane Couette box with positive periods, suppose every critical field at `q = 1/2` is independent of `x`.
Then for `q` sufficiently close to `1/2`, depending only on the box, `R_G = R_L = R_E / (2 √(q(1-q)))`. -/
theorem thm_nearhalf (Lx Lz : ℝ) (hLx : 0 < Lx) (hLz : 0 < Lz)
    (hK : ∀ w ∈ (couette Lx Lz (1 / 2)).criticalFields, (couette Lx Lz (1 / 2)).StreamwiseIndependent w) :
    ∃ ε > (0 : ℝ), ∀ q : ℝ, |q - 1 / 2| < ε →
      (couette Lx Lz q).globalLimit = (couette Lx Lz q).linearLimit ∧
      (couette Lx Lz q).linearLimit = (((couette Lx Lz q).energyLimit / (2 * Real.sqrt (q * (1 - q))) : ℝ) : EReal) :=
  Near.nearhalf Lx Lz hLx hLz hK

/-- For every flow of Section 2, `R^*` is the smallest energy limit over all periods, and the energy limit of the infinite channel or pipe. In detail: `ν^*`
is positive, no domain of the same kind (channel or pipe) with positive periods and the same profile and rotation has a smaller energy limit, some choice of the periods gives
exactly this one, and so does the domain without periods. -/
theorem least_energy_limit (F : ShearFlow) (hF : F.Admissible) :
    0 < F.supViscosity ∧
      (∀ D : Domain, D.PosPeriods → (D.IsPipe ↔ F.domain.IsPipe) → F.leastEnergyLimit ≤ (F.withDomain D).energyLimit) ∧
      (∃ D : Domain, D.IsPeriodic ∧ D.PosPeriods ∧ (D.IsPipe ↔ F.domain.IsPipe) ∧
        (F.withDomain D).energyLimit = F.leastEnergyLimit) ∧
      ∀ D : Domain, ¬ D.IsPeriodic → (D.IsPipe ↔ F.domain.IsPipe) → (F.withDomain D).energyLimit = F.leastEnergyLimit :=
  least_energy_limit_proof F hF

/-- **Theorem 5.** Take a flow of Section 2 with `U` and `q` as in Theorem 2, and assume (H) (`HypothesisH1`). There are a margin `δ > 0` and a rate `rate > 0`,
depending on `U` and `q` only. For `0 < R ≤ R^* + δ` each solution satisfies `‖u(t)‖ ≤ 2 exp(-rate t) ‖u(0)‖` for every `t ≥ 0`, whatever its size.
This holds for all positive periods in the same geometry as `F` and in the corresponding infinite channel or pipe.
So `R_G ≥ R^* + δ` throughout. The periods of `F.domain` play no role in `R^*`, `δ` and `rate`,
only whether `F.domain` is a channel or a pipe. -/
theorem thm_periods (F : ShearFlow) (hF : F.Admissible) (hwall : F.ShearAtWall) (htilt : F.TiltNonzero)
    (h : F.HypothesisH1) :
    ∃ δ > 0, ∃ rate > 0, ∀ D : Domain, D.PosPeriods → (D.IsPipe ↔ F.domain.IsPipe) →
      (∀ R, 0 < R → R ≤ F.leastEnergyLimit + δ → ∀ u G, (F.withDomain D).IsLerayHopf (1 / R) u G →
        ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * Real.exp (-rate * t) * ‖u 0‖) ∧
      ((F.leastEnergyLimit + δ : ℝ) : EReal) ≤ (F.withDomain D).globalLimit :=
  thm_periods_proof F hF hwall htilt h

/-- **Proposition 1**, plane Couette flow: (H) holds, at every rotation number. -/
theorem prop_H1_couette (Lx Lz q : ℝ) : (couette Lx Lz q).HypothesisH1 :=
  prop_H1_couette_proof Lx Lz q

/-- The bounds that the paper gives after Proposition 1 for plane Couette flow, `20.66 < R^* < 20.67`. And every critical wavevector has the form `(0, b)`. -/
theorem prop_H1_couette_numbers (Lx Lz q : ℝ) :
    20.66 < (couette Lx Lz q).leastEnergyLimit ∧ (couette Lx Lz q).leastEnergyLimit < 20.67 ∧
      ∀ k ∈ (couette Lx Lz q).criticalWavevectors, k.1 = 0 :=
  prop_H1_couette_numbers_proof Lx Lz q

/-- **Theorem 5 for plane Couette flow**, without further hypotheses, at every rotation number `q ≠ 1/2`, for all periods and in the infinite
channel. The decay bound holds for every `t ≥ 0`. -/
theorem thm_periods_couette (q : ℝ) (hq : q ≠ 1 / 2) :
    ∃ δ > 0, ∃ rate > 0, ∀ D : Domain, D.PosPeriods → ¬ D.IsPipe →
      (∀ R, 0 < R → R ≤ (couette 1 1 q).leastEnergyLimit + δ →
        ∀ u G, ((couette 1 1 q).withDomain D).IsLerayHopf (1 / R) u G →
          ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * Real.exp (-rate * t) * ‖u 0‖) ∧
      (((couette 1 1 q).leastEnergyLimit + δ : ℝ) : EReal) ≤ ((couette 1 1 q).withDomain D).globalLimit := by
  obtain ⟨δ, hδ, rate, hrate, h⟩ := thm_periods (couette 1 1 q) (couette_admissible one_pos one_pos q)
    (couette_shearAtWall 1 1 q) (couette_tiltNonzero 1 1 hq) (prop_H1_couette 1 1 q)
  exact ⟨δ, hδ, rate, hrate, fun D hD hpipe => h D hD ⟨fun hp => (hpipe hp).elim, fun hp => hp.elim⟩⟩

/-- **Proposition 1**, plane Poiseuille flow: (H) holds, at every rotation number. -/
theorem prop_H1_poiseuille (Lx Lz q : ℝ) : (poiseuille Lx Lz q).HypothesisH1 :=
  prop_H1_poiseuille_proof Lx Lz q

/-- The bounds that the paper gives after Proposition 1 for plane Poiseuille flow, `49.60 < R^* < 49.70`. And every critical wavevector has the form
`(0, b)`. -/
theorem prop_H1_poiseuille_numbers (Lx Lz q : ℝ) :
    49.60 < (poiseuille Lx Lz q).leastEnergyLimit ∧ (poiseuille Lx Lz q).leastEnergyLimit < 49.70 ∧
      ∀ k ∈ (poiseuille Lx Lz q).criticalWavevectors, k.1 = 0 :=
  prop_H1_poiseuille_numbers_proof Lx Lz q

/-- **Theorem 5 for plane Poiseuille flow**, without further hypotheses, at every rotation number, for all periods and in the infinite channel. The decay bound holds for every `t ≥ 0`. -/
theorem thm_periods_poiseuille (q : ℝ) :
    ∃ δ > 0, ∃ rate > 0, ∀ D : Domain, D.PosPeriods → ¬ D.IsPipe →
      (∀ R, 0 < R → R ≤ (poiseuille 1 1 q).leastEnergyLimit + δ →
        ∀ u G, ((poiseuille 1 1 q).withDomain D).IsLerayHopf (1 / R) u G →
          ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * Real.exp (-rate * t) * ‖u 0‖) ∧
      (((poiseuille 1 1 q).leastEnergyLimit + δ : ℝ) : EReal) ≤ ((poiseuille 1 1 q).withDomain D).globalLimit := by
  obtain ⟨δ, hδ, rate, hrate, h⟩ := thm_periods (poiseuille 1 1 q) (poiseuille_admissible one_pos one_pos q)
    (poiseuille_shearAtWall 1 1 q) (poiseuille_tiltNonzero 1 1 q) (prop_H1_poiseuille 1 1 q)
  exact ⟨δ, hδ, rate, hrate, fun D hD hpipe => h D hD ⟨fun hp => (hpipe hp).elim, fun hp => hp.elim⟩⟩

/-- **Proposition 1**, pipe flow: (H) holds. -/
theorem prop_H1_pipe (Lx : ℝ) : (pipeFlow Lx).HypothesisH1 :=
  prop_H1_pipe_proof Lx

/-- The bounds that the paper gives after Proposition 1 for pipe flow, `81.40 < R^* < 81.55`. And every critical wavevector has the form
`(a, ±1)`. -/
theorem prop_H1_pipe_numbers (Lx : ℝ) : 81.40 < (pipeFlow Lx).leastEnergyLimit ∧ (pipeFlow Lx).leastEnergyLimit < 81.55 ∧
    ∀ k ∈ (pipeFlow Lx).criticalWavevectors, k.2 = 1 ∨ k.2 = -1 :=
  prop_H1_pipe_numbers_proof Lx

/-- **Theorem 5 for pipe flow**, without further hypotheses, for all periods and in the infinite pipe. The decay bound holds for every `t ≥ 0`. -/
theorem thm_periods_pipe :
    ∃ δ > 0, ∃ rate > 0, ∀ D : Domain, D.PosPeriods → D.IsPipe →
      (∀ R, 0 < R → R ≤ (pipeFlow 1).leastEnergyLimit + δ →
        ∀ u G, ((pipeFlow 1).withDomain D).IsLerayHopf (1 / R) u G →
          ∀ t, 0 ≤ t → ‖u t‖ ≤ 2 * Real.exp (-rate * t) * ‖u 0‖) ∧
      (((pipeFlow 1).leastEnergyLimit + δ : ℝ) : EReal) ≤ ((pipeFlow 1).withDomain D).globalLimit := by
  obtain ⟨δ, hδ, rate, hrate, h⟩ := thm_periods (pipeFlow 1) (pipeFlow_admissible one_pos) (pipeFlow_shearAtWall 1) (pipeFlow_tiltNonzero 1)
    (prop_H1_pipe 1)
  exact ⟨δ, hδ, rate, hrate, fun D hD hpipe => h D hD ⟨fun _ => trivial, fun _ => hpipe⟩⟩

/-- **Theorem 6.** Plane Couette flow without rotation, with spanwise period `1.2 π` and streamwise period `1.75 π`, `2 π`, `3 π` or `4 π`, is
globally stable for every `0 < R ≤ R_c`, with `R_c = 24.25`, `23.63`, `22.07`, `21.50`. -/
theorem thm_numbers (i : Fin 4) (R : ℝ) (hR : 0 < R) (hRc : R ≤ (couetteTable i).2) :
    (couette ((couetteTable i).1 * Real.pi) (1.2 * Real.pi) 0).GloballyStable (1 / R) := by
  have hν : 1 / (couetteTable i).2 ≤ 1 / R := one_div_le_one_div_of_le hR hRc
  have hpos : 0 < (couetteTable i).1 * Real.pi := mul_pos (by fin_cases i <;> norm_num [couetteTable]) Real.pi_pos
  have hpos' : 0 < 1.2 * Real.pi := by positivity
  rcases lt_or_ge (1 / R) (257 / 5000) with h | h
  · rw [show (1.2 : ℝ) = 6 / 5 by norm_num]
    fin_cases i
    · have h1 := Cert.BoxA.stable (ν := 1 / R) (le_trans (by norm_num [couetteTable]) hν) h
      rwa [show (7 / 4 : ℝ) = (couetteTable 0).1 by norm_num [couetteTable]] at h1
    · have h1 := Cert.BoxB.stable (ν := 1 / R) (le_trans (by norm_num [couetteTable]) hν) h
      rwa [show (2 : ℝ) = (couetteTable 1).1 by norm_num [couetteTable]] at h1
    · have h1 := Cert.BoxC.stable (ν := 1 / R) (le_trans (by norm_num [couetteTable]) hν) h
      rwa [show (3 : ℝ) = (couetteTable 2).1 by norm_num [couetteTable]] at h1
    · have h1 := Cert.BoxD.stable (ν := 1 / R) (le_trans (by norm_num [couetteTable]) hν) h
      rwa [show (4 : ℝ) = (couetteTable 3).1 by norm_num [couetteTable]] at h1
  · refine (ShearFlow.stable_above (couette ((couetteTable i).1 * Real.pi) (1.2 * Real.pi) 0) (Roll.admissible_couette hpos hpos' 0) trivial ?_).1
    exact lt_of_lt_of_le (Couette.criticalViscosity_couette_lt hpos hpos') (le_trans (by norm_num) h)

/-- The bounds of Theorem 6 lie beyond the energy limit: in these boxes `R_E < 20.7315`, so the range of global stability is larger than the
range of the energy method by the factors `1.169`, `1.139`, `1.064`, `1.037` at least. -/
theorem numbers_beyond_energy_limit (i : Fin 4) :
    0 < (couette ((couetteTable i).1 * Real.pi) (1.2 * Real.pi) 0).energyLimit ∧
      (couette ((couetteTable i).1 * Real.pi) (1.2 * Real.pi) 0).energyLimit < 20.7315 ∧
      ![1.169, 1.139, 1.064, 1.037] i * (couette ((couetteTable i).1 * Real.pi) (1.2 * Real.pi) 0).energyLimit
        < (couetteTable i).2 := by
  have hpos : ∀ j : Fin 4, 0 < (couetteTable j).1 := by
    intro j; fin_cases j <;> norm_num [couetteTable]
  obtain ⟨h₀, h₁⟩ := couette_energyLimit_lt ((couetteTable i).1 * Real.pi) (mul_pos (hpos i) Real.pi_pos)
  refine ⟨h₀, h₁, ?_⟩
  revert h₀ h₁
  generalize (couette ((couetteTable i).1 * Real.pi) (1.2 * Real.pi) 0).energyLimit = r
  intro h₀ h₁
  fin_cases i <;> norm_num [couetteTable] at h₁ ⊢ <;> linarith

/-- **Theorem 7.** Pipe flow `U = 1 - r²` with the period `L_x = 2 π / a₀`, `a₀ = 5/2`, `1`, `5/8`, `1/2` or `5/16`, is globally stable for every `0 < R ≤ R_c`, with
`R_c = 87.3`, `82.7`, `82.3`, `82.2`, `82.0`. -/
theorem thm_pipe (i : Fin 5) (R : ℝ) (hR : 0 < R) (hRc : R ≤ (pipeTable i).2) : (pipeFlow (2 * Real.pi / (pipeTable i).1)).GloballyStable (1 / R) := by
  have hν : 1 / (pipeTable i).2 ≤ 1 / R := one_div_le_one_div_of_le hR hRc
  fin_cases i
  · have h := Cert.PipeData.L126.stable (ν := 1 / R) (le_trans (by norm_num [pipeTable]) hν)
    rwa [show (((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = (pipeTable 0).1 by norm_num [pipeTable]] at h
  · have h := Cert.PipeData.L314.stable (ν := 1 / R) (le_trans (by norm_num [pipeTable]) hν)
    rwa [show (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = (pipeTable 1).1 by norm_num [pipeTable]] at h
  · have h := Cert.PipeData.L503.stable (ν := 1 / R) (le_trans (by norm_num [pipeTable]) hν)
    rwa [show (((5 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = (pipeTable 2).1 by norm_num [pipeTable]] at h
  · have h := Cert.PipeData.L628.stable (ν := 1 / R) (le_trans (by norm_num [pipeTable]) hν)
    rwa [show (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = (pipeTable 3).1 by norm_num [pipeTable]] at h
  · have h := Cert.PipeData.L1005.stable (ν := 1 / R) (le_trans (by norm_num [pipeTable]) hν)
    rwa [show (((5 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) = (pipeTable 4).1 by norm_num [pipeTable]] at h

/-- The bounds of Theorem 7 lie beyond the energy limit: for these five lengths `R_E` is less than `82.88`, `81.545`, `81.634`, `81.545` and `81.591`, so
the range of global stability is larger than the range of the energy method by the factors `1.053`, `1.014`, `1.008`, `1.008`, `1.005` at least. -/
theorem pipe_beyond_energy_limit (i : Fin 5) :
    0 < (pipeFlow (2 * Real.pi / (pipeTable i).1)).energyLimit ∧
      (pipeFlow (2 * Real.pi / (pipeTable i).1)).energyLimit < ![82.88, 81.545, 81.634, 81.545, 81.591] i ∧
      ![1.053, 1.014, 1.008, 1.008, 1.005] i * (pipeFlow (2 * Real.pi / (pipeTable i).1)).energyLimit < (pipeTable i).2 :=
  Tube.pipe_beyond_energy_limit_proof i

/-- The field is divergence free, zero at both walls, and in every box whose spanwise period is a positive multiple of `4π/3` it has
the averages `-⟨u v⟩ = 16/35` and `⟨|∇u|²⟩ = 604/63`. So for `R > 0` the number `-⟨u v⟩ - ⟨|∇u|²⟩ / R`, production minus dissipation in plane Couette
flow, is positive if and only if `R > 755/36`. By the energy identity, which is not stated here, this number is the initial rate of change of the energy
`⟨|u|²⟩ / 2`. -/
theorem hand_field (Lx : ℝ) (hLx : 0 < Lx) (n : ℕ) (hn : 0 < n) :
    (∀ p, divergence handField p = 0) ∧ (∀ p : Point, |p.2.1| = 1 → handField p = 0) ∧
      ((∀ p, handField (p + (Lx, 0, 0)) = handField p) ∧
        ∀ p, handField (p + (0, 0, n * (4 * Real.pi / 3))) = handField p) ∧
      -(⨍ p in (Domain.channel Lx (n * (4 * Real.pi / 3))).cell, handField p 0 * handField p 1) = 16 / 35 ∧
      (⨍ p in (Domain.channel Lx (n * (4 * Real.pi / 3))).cell, ‖gradient handField p‖ ^ 2) = 604 / 63 ∧
      ∀ R : ℝ, 0 < R →
        (0 < -(⨍ p in (Domain.channel Lx (n * (4 * Real.pi / 3))).cell, handField p 0 * handField p 1) -
          1 / R * ⨍ p in (Domain.channel Lx (n * (4 * Real.pi / 3))).cell, ‖gradient handField p‖ ^ 2 ↔
          755 / 36 < R) :=
  hand_field_proof Lx hLx n hn

end ShearStability
