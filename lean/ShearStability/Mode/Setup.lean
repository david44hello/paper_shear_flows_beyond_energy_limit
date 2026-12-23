-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

/-!
# One Fourier mode of a disturbance

A mode `f(y) exp(i(a x + b z))` in the channel, or `f(r) exp(i(a x + m θ))` in the pipe, is a function `f` of one real
variable with three complex components: `0` along the stream, `1` normal to the wall, `2` the third one. The channel has
the weight `ρ = 1` and a constant `b`. The pipe has `ρ = r` and `b = m / r`. The wall is the right end `β` of the
interval.
-/

@[expose] public section

namespace ShearStability.Mode

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

/-- The coefficients of a mode: the interval `(α, β)` with the wall at `β`, the weight, the two wavenumbers. -/
structure Coeff : Type where
  α : ℝ
  β : ℝ
  a : ℝ
  b : ℝ → ℝ
  ρ : ℝ → ℝ

/-- The weight and the second wavenumber are smooth up to the wall and beyond, the weight is positive, and the wavevector
does not vanish. -/
structure Coeff.Regular (c : Coeff) : Prop where
  lt : c.α < c.β
  smooth_b : ContDiffOn ℝ ∞ c.b (Ioi c.α)
  smooth_ρ : ContDiffOn ℝ ∞ c.ρ (Ioi c.α)
  ρ_pos : ∀ y, c.α < y → 0 < c.ρ y
  wavevector : ∀ y, c.α < y → c.a ≠ 0 ∨ c.b y ≠ 0

/-- Test modes: smooth, with compact support in the open interval, and divergence free. -/
structure Coeff.IsTest (c : Coeff) (φ : ℝ → Fin 3 → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  support : ∃ y₁ y₂, c.α < y₁ ∧ y₂ < c.β ∧ ∀ y, y ∉ Icc y₁ y₂ → φ y = 0
  divergence_eq_zero : ∀ y, c.α < y → y < c.β →
    deriv (fun t => (c.ρ t : ℂ) * φ t 1) y + Complex.I * c.ρ y * (c.a * φ y 0 + c.b y * φ y 2) = 0

/-- A mode with a weak derivative `g`: absolutely continuous, zero at the wall, and divergence free. -/
structure Coeff.IsMode (c : Coeff) (f g : ℝ → Fin 3 → ℂ) : Prop where
  integrable : ∀ y, c.α < y → y < c.β → ∀ i, IntervalIntegrable (fun t => g t i) volume y c.β
  eq_integral : ∀ y, c.α < y → y ≤ c.β → ∀ i, f y i = -∫ t in y..c.β, g t i
  divergence_eq_zero : ∀ᵐ y ∂volume.restrict (Ioo c.α c.β),
    c.ρ y * g y 1 + deriv c.ρ y * f y 1 + Complex.I * c.ρ y * (c.a * f y 0 + c.b y * f y 2) = 0

end ShearStability.Mode
