-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Place

/-!
# Fields with one wavevector, and the critical fields

`IsWaveField C k φ` (in the definitions) are the smooth fields. A weak wave is a local `H¹` limit of them. The functionals `unitPair`, `unitLin`,
`unitConv` and `waveEnergy` are integrals over the piece of length one. If the wavevectors cancel, this is the integral over the cross-section.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-- The phase `k · h`. -/
noncomputable def phaseOf (k h : ℝ × ℝ) : ℂ := Complex.exp (Complex.I * (k.1 * h.1 + k.2 * h.2 : ℝ))

/-- A field on the flow region and its gradient: the limit, in `H¹` of every window, of smooth fields with the wavevector `k`. -/
def IsWeakWave (C : Domain) (k : ℝ × ℝ) (w : Point → CVec) (G : Point → CMat) : Prop :=
  (∀ L, MemLp w 2 (C.windowMeasure L) ∧ MemLp G 2 (C.windowMeasure L)) ∧
    ∃ ψ : ℕ → Point → CVec, (∀ n, IsWaveField C k (ψ n)) ∧
      ∀ L, Tendsto (fun n => winOf C L (ψ n) (gradientC (ψ n))) atTop (𝓝 (winOf C L w G))

/-- `∫ w · χ` over the piece of length one. -/
noncomputable def unitPair (C : Domain) (w χ : Point → CVec) : ℂ := ∫ p in C.unitCell, ∑ i, w p i * χ p i

/-- The linearized operator applied to `w` and tested with `χ`, over the piece of length one. -/
noncomputable def unitLin (F : ShearFlow) (ν : ℝ) (w : Point → CVec) (G : Point → CMat) (χ : Point → CVec) : ℂ :=
  ∫ p in F.domain.unitCell, (-ν * ∑ ji, G p ji * gradientC χ p ji - F.base p * ∑ i, G p (0, i) * χ p i
    - (∑ j, w p j * (partialD j F.base p : ℂ)) * χ p 0 + F.rotation * (w p 1 * χ p 0 - w p 0 * χ p 1))

/-- The nonlinear term, tested with `χ`, over the piece of length one. -/
noncomputable def unitConv (C : Domain) (χ w w' : Point → CVec) : ℂ :=
  ∫ p in C.unitCell, ∑ l, ∑ i, w p i * conj (w' p l) * gradientC χ p (l, i)

/-- The energy form at viscosity `ν`, polarized, over the piece of length one: `ν ⟨∇w, ∇w'⟩ + ⟨U' w, w'⟩`. -/
noncomputable def waveEnergy (F : ShearFlow) (ν : ℝ) (w : Point → CVec) (G : Point → CMat) (w' : Point → CVec)
    (G' : Point → CMat) : ℂ :=
  ∫ p in F.domain.unitCell, (ν * ∑ ji, G p ji * conj (G' p ji)
    + (w p 0 * ∑ j, conj (w' p j) * (partialD j F.base p : ℂ) + conj (w' p 0) * ∑ j, w p j * (partialD j F.base p : ℂ)) / 2)

/-- The energy form at viscosity `ν` over the window. -/
noncomputable def winEnergy (F : ShearFlow) (L ν : ℝ) (W : WinPair F.domain L) : ℝ :=
  ν * ‖W.snd‖ ^ 2 + ∫ p in F.domain.window L, (W.fst p 0 * ∑ j, conj (W.fst p j) * (partialD j F.base p : ℂ)).re

/-- The measure of the angles: `2π` in the pipe, `1` in the channel. -/
noncomputable def Domain.turnVol : Domain → ℝ
  | .channel _ _ => 1
  | .infiniteChannel => 1
  | .pipe _ => 2 * Real.pi
  | .infinitePipe => 2 * Real.pi

/-- All places of the domain without periods. -/
def Domain.allPlaces : Domain → Set (ℝ × ℝ)
  | .channel _ _ => univ
  | .infiniteChannel => univ
  | .pipe _ => univ ×ˢ Ioc 0 (2 * Real.pi)
  | .infinitePipe => univ ×ˢ Ioc 0 (2 * Real.pi)

/-- The component of a local test field with the wavevector `k`: the average of `exp(-i k · h) φ(· + h)` over all places. -/
noncomputable def average (C : Domain) (k : ℝ × ℝ) (φ : Point → CVec) (p : Point) : CVec :=
  (C.turnVol)⁻¹ • ∫ h in C.allPlaces, conj (phaseOf k h) • C.seen h φ p

/-- The critical fields, one for each critical wavevector: (H) in the form in which it is used. -/
structure CriticalFamily (F : ShearFlow) : Type where
  KK : Finset (ℝ × ℝ)
  mem_iff : ∀ k, k ∈ KK ↔ k ∈ F.criticalWavevectors
  field : ℝ × ℝ → Point → CVec
  grad : ℝ × ℝ → Point → CMat
  weak : ∀ k ∈ KK, IsWeakWave F.domain k (field k) (grad k)
  nonzero : ∀ k ∈ KK, ∀ L > 0, winOf F.domain L (field k) (grad k) ≠ 0
  critical : ∀ k ∈ KK, ∀ ψ, IsWaveField F.domain k ψ →
    waveEnergy F F.supViscosity (field k) (grad k) ψ (gradientC ψ) = 0
  simple : ∀ k ∈ KK, ∀ w G, IsWeakWave F.domain k w G →
    (∀ ψ, IsWaveField F.domain k ψ → waveEnergy F F.supViscosity w G ψ (gradientC ψ) = 0) →
      ∃ c : ℂ, ∀ L, winOf F.domain L w G = c • winOf F.domain L (field k) (grad k)

namespace CriticalFamily

variable {F : ShearFlow} (fam : CriticalFamily F)

/-- The critical disturbances with constant amplitudes, in the window. -/
noncomputable def space (L : ℝ) : Submodule ℂ (WinPair F.domain L) :=
  Submodule.span ℂ (Set.range fun k : fam.KK => winOf F.domain L (fam.field k) (fam.grad k))

instance (L : ℝ) : FiniteDimensional ℂ (fam.space L) := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- The part of a field in the window that is orthogonal to the critical disturbances with constant amplitudes. -/
noncomputable def off (L : ℝ) : WinPair F.domain L →L[ℂ] WinPair F.domain L :=
  ContinuousLinearMap.id ℂ _ - (fam.space L).starProjection

end CriticalFamily

end ShearStability
