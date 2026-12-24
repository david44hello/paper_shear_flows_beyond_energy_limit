-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.BoxEnergy
public import ShearStability.Pipe.Critical
public import ShearStability.Pipe.Finite

/-!
# The condition (H) for pipe flow, and its shear at the wall
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

namespace Tube

private theorem isWaveField_pipe (L : ℝ) (k : ℝ × ℝ) (φ : Point → CVec) : IsWaveField (.pipe L) k φ ↔ IsWaveField (.pipe 1) k φ :=
  ⟨fun h => ⟨h.smooth, h.wavevector, h.divergence_eq_zero, h.zero_near_walls⟩, fun h => ⟨h.smooth, h.wavevector, h.divergence_eq_zero, h.zero_near_walls⟩⟩

private theorem spaceVk_pipe (L : ℝ) (k : ℝ × ℝ) : (spaceVk (.pipe L) k : Submodule ℂ (WavePair (.pipe 1))) = spaceVk (.pipe 1) k := by
  have h : {w : WavePair (.pipe 1) | ∃ φ, IsWaveField (.pipe L) k φ ∧ w.fst =ᵐ[(Domain.pipe 1).unitMeasure] φ ∧
      w.snd =ᵐ[(Domain.pipe 1).unitMeasure] gradientC φ} = {w | ∃ φ, IsWaveField (.pipe 1) k φ ∧
        w.fst =ᵐ[(Domain.pipe 1).unitMeasure] φ ∧ w.snd =ᵐ[(Domain.pipe 1).unitMeasure] gradientC φ} := by
    simp only [isWaveField_pipe L]
  change (Submodule.span ℂ {w : WavePair (.pipe 1) | ∃ φ, IsWaveField (.pipe L) k φ ∧
    w.fst =ᵐ[(Domain.pipe 1).unitMeasure] φ ∧ w.snd =ᵐ[(Domain.pipe 1).unitMeasure] gradientC φ}).topologicalClosure = _
  rw [h]
  rfl

private theorem waveViscosity_pipe (L : ℝ) (k : ℝ × ℝ) : (pipeFlow L).waveViscosity k = (pipeFlow 1).waveViscosity k := by
  change sSup {r | ∃ w ∈ (spaceVk (.pipe L) k : Submodule ℂ (WavePair (.pipe 1))), w ≠ 0 ∧ r = -((pipeFlow 1).waveProduction w.fst w.fst).re / ‖w.snd‖ ^ 2} = _
  rw [spaceVk_pipe]
  rfl

theorem supViscosity_pipe (L : ℝ) : (pipeFlow L).supViscosity = (pipeFlow 1).supViscosity := by
  rw [ShearFlow.supViscosity, ShearFlow.supViscosity]
  simp only [waveViscosity_pipe]
  rfl

theorem criticalWavevectors_pipe (L : ℝ) : (pipeFlow L).criticalWavevectors = (pipeFlow 1).criticalWavevectors := by
  rw [ShearFlow.criticalWavevectors, ShearFlow.criticalWavevectors]
  simp only [waveViscosity_pipe, supViscosity_pipe]
  rfl

private theorem hypothesis_pipe (L : ℝ) : (pipeFlow L).HypothesisH1 := by
  obtain ⟨h1, h2, h3⟩ := hypothesisH1_pipe
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · rwa [criticalWavevectors_pipe]
  · rwa [criticalWavevectors_pipe]
  · rw [criticalWavevectors_pipe] at hk
    have h := h3 k hk
    rw [← supViscosity_pipe L, ← show (spaceVk (.pipe L) k : Submodule ℂ (WavePair (.pipe 1))) = spaceVk (pipeFlow 1).domain k from spaceVk_pipe L k] at h
    exact h

/-- The energy limit of the pipe of length `2 π` is below `81.545` (`BoxEnergy.lean`). -/
theorem lt_supViscosity_pipe : 1 / 81.55 < (pipeFlow 1).supViscosity := by
  obtain ⟨h1, h2⟩ := pipe_energyLimit_lt 1
  have h3 := criticalViscosity_le_supViscosity (pipeFlow 1) (pipeFlow_admissible one_pos) (.pipe (2 * Real.pi / (pipeTable 1).1))
    (show 0 < 2 * Real.pi / (pipeTable 1).1 by simp [pipeTable, Real.pi_pos]) Iff.rfl
  refine lt_of_lt_of_le ?_ h3
  change 1 / 81.55 < (pipeFlow (2 * Real.pi / (pipeTable 1).1)).criticalViscosity
  replace h2 : (pipeFlow (2 * Real.pi / (pipeTable 1).1)).energyLimit < 81.545 := h2
  rw [ShearFlow.energyLimit] at h1 h2
  have h4 := one_div_pos.1 h1
  rw [div_lt_iff₀ h4] at h2
  rw [div_lt_iff₀ (by norm_num)]
  linarith

end Tube

/-- **Proposition 1**, pipe flow. -/
theorem prop_H1_pipe_proof (Lx : ℝ) : (pipeFlow Lx).HypothesisH1 := Tube.hypothesis_pipe Lx

theorem prop_H1_pipe_numbers_proof (Lx : ℝ) : 81.40 < (pipeFlow Lx).leastEnergyLimit ∧ (pipeFlow Lx).leastEnergyLimit < 81.55 ∧
    ∀ k ∈ (pipeFlow Lx).criticalWavevectors, k.2 = 1 ∨ k.2 = -1 := by
  have h1 := Tube.lt_supViscosity_pipe
  have h2 := Tube.supViscosity_pipe_le
  have h0 : 0 < (pipeFlow 1).supViscosity := lt_trans (by norm_num) h1
  rw [ShearFlow.leastEnergyLimit, Tube.supViscosity_pipe, Tube.criticalWavevectors_pipe]
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · rw [lt_div_iff₀ h0]; linarith
  · rw [div_lt_iff₀ h0]; rw [div_lt_iff₀ (by norm_num)] at h1; linarith
  · obtain ⟨m, hm, e, -⟩ := Tube.critical_pipe hk
    have e2 : k.2 = m := congrArg Prod.snd e
    rcases (abs_eq zero_le_one).1 hm with rfl | rfl
    · exact Or.inl (by rw [e2]; norm_num)
    · exact Or.inr (by rw [e2]; norm_num)

theorem pipeFlow_shearAtWall (Lx : ℝ) : (pipeFlow Lx).ShearAtWall := by
  refine Or.inr ⟨trivial, ?_⟩
  have h : HasDerivWithinAt (fun s : ℝ => 1 - s) (-1) (Icc 0 1) 1 := (((hasDerivAt_id (1 : ℝ)).const_sub 1)).hasDerivWithinAt
  change derivWithin (fun s : ℝ => 1 - s) (Icc 0 1) 1 ≠ 0
  rw [h.derivWithin (uniqueDiffOn_Icc one_pos 1 ⟨zero_le_one, le_rfl⟩)]
  norm_num

theorem pipeFlow_tiltNonzero (Lx : ℝ) : (pipeFlow Lx).TiltNonzero := by
  refine Or.inr ⟨trivial, 1 / 2, by norm_num, ?_⟩
  change deriv (fun s : ℝ => 1 - s) (1 / 2) ≠ 0
  rw [(hasDerivAt_pipe _).deriv]
  norm_num

end ShearStability
