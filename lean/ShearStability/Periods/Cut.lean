-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.CutMean

/-!
# Local test fields with a given component
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C : Domain}

/-- Every smooth field with a wavevector `k ≠ 0` is the component of a local test field. -/
theorem exists_local_of_wave {k : ℝ × ℝ} (_hk : C.IsWavevector k) (h0 : k ≠ 0) {ψ : Point → CVec} (hψ : IsWaveField C k ψ) :
    ∃ L > 0, ∃ φ, IsLocalTest C L φ ∧ average C k φ = ψ :=
  ⟨1, one_pos, CutWave.exists_local hψ h0⟩

/-- A mean flow along the stream without net flux is the component of a local test field with the wavevector zero. -/
theorem exists_local_of_meanFlow {g : Point → CVec} (hg : IsWaveField C 0 g) (h₁ : ∀ p, g p 1 = 0 ∧ g p 2 = 0)
    (hflux : ∫ p in C.unitCell, g p 0 = 0) : ∃ L > 0, ∃ φ, IsLocalTest C L φ ∧ average C 0 φ = g := by
  refine ⟨1, one_pos, ?_⟩
  by_cases hC : C.IsPipe
  · exact CutMean.exists_local_pipe_mean hC hg h₁ hflux
  · exact CutMean.exists_local_channel_mean hC hg h₁ hflux

end ShearStability
