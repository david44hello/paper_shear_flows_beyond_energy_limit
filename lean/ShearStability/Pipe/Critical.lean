-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.Near.All
public import ShearStability.Pipe.Gaps

/-!
# The pipe: an upper bound for the critical viscosity

For `m = 1` and `0 ≤ a ≤ 5/2` the energy form is nonnegative at `ν = 1 / 81.41`.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Cert

namespace Tube

theorem modePos_near {a : ℝ} (ha : |a| ≤ 5 / 2) {m : ℤ} (hm : |m| = 1) : ModePos (100 / 8141) (fun r => -2 * r) (fun _ => 0) (fun _ => 0) a m := by
  refine modePos_abs ?_
  have h := PipeData.Near.all (abs_nonneg a) ha
  have h0 : rf Row.nil (2 ^ 21) = fun _ => (0 : ℝ) := by funext r; simp [rf]
  rw [rf_tB, h0] at h
  rw [hm]
  exact_mod_cast h

/-- The critical viscosity is at most `1 / 81.41`. -/
theorem supViscosity_pipe_le : (pipeFlow 1).supViscosity ≤ 100 / 8141 := by
  by_contra hcon
  have hadm : (pipeFlow 1).Admissible := pipeFlow_admissible one_pos
  obtain ⟨k, hk⟩ := criticalWavevectors_nonempty (pipeFlow 1) hadm
  obtain ⟨m, hm, e, ha⟩ := critical_pipe hk
  refine (mem_criticalWavevectors_iff (pipeFlow 1) hadm hk.1 hk.2.1).1 hk ?_
  rw [e]
  refine ⟨_, sub_pos.2 (not_le.1 hcon), fun ψ hψ _ => ?_⟩
  have h := dens_nonneg_of_modePos (modePos_near ha.le hm) hψ
  have e1 := waveEnergy_re_eq (pipeFlow 1) hadm hψ (pipeFlow 1).supViscosity
  have e2 := waveEnergy_re_eq (pipeFlow 1) hadm hψ (100 / 8141)
  have e3 := waveEnergy_pipe one_pos hψ (100 / 8141)
  have h1 : 0 ≤ 2 * Real.pi * ∫ r in (0 : ℝ)..1, waveDens (100 / 8141) ψ r := mul_nonneg (by have := Real.pi_pos; positivity) h
  rw [← e3, e2] at h1
  rw [e1]
  linarith

end Tube

end ShearStability
