-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Defs.All
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# A disturbance seen from one place

A place is `h = (h₁, h₂)`: a shift by `h₁` along the stream, and a shift by `h₂` along `z` in the channel or a rotation by the angle `h₂` in the
pipe. Every disturbance is observed in a window around a place. The windows, and the fields in them, do not know the periods of the domain. So a
domain `C` stands here only for its kind, channel or pipe, and `D` is the domain of the flow.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- A real velocity as a complex one. -/
noncomputable def toC (f : Vec) : CVec := WithLp.toLp 2 fun i => (f i : ℂ)

/-- A real gradient as a complex one. -/
noncomputable def toCMat (G : Mat) : CMat := WithLp.toLp 2 fun ji => (G ji : ℂ)

/-- The entries of the rotation of the cross-section. -/
noncomputable def rotEntry (ϑ : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, Real.cos ϑ, -Real.sin ϑ], ![0, Real.sin ϑ, Real.cos ϑ]]

namespace Domain

/-- The motion of the flow region that brings the origin to the place `h`. -/
noncomputable def move : Domain → ℝ × ℝ → Point → Point
  | channel _ _, h, p => p + (h.1, 0, h.2)
  | infiniteChannel, h, p => p + (h.1, 0, h.2)
  | pipe _, h, p => rotatePoint h.2 (p + (h.1, 0, 0))
  | infinitePipe, h, p => rotatePoint h.2 (p + (h.1, 0, 0))

/-- The rotation of velocities that belongs to the motion. -/
noncomputable def turn : Domain → ℝ × ℝ → CVec → CVec
  | channel _ _, _, f => f
  | infiniteChannel, _, f => f
  | pipe _, h, f => rotateVec h.2 f
  | infinitePipe, h, f => rotateVec h.2 f

/-- The rotation of gradients that belongs to the motion. -/
noncomputable def turnMat : Domain → ℝ × ℝ → CMat → CMat
  | channel _ _, _, G => G
  | infiniteChannel, _, G => G
  | pipe _, h, G => WithLp.toLp 2 fun ji => ∑ j, ∑ i, (rotEntry h.2 ji.1 j * rotEntry h.2 ji.2 i : ℝ) * G (j, i)
  | infinitePipe, h, G => WithLp.toLp 2 fun ji => ∑ j, ∑ i, (rotEntry h.2 ji.1 j * rotEntry h.2 ji.2 i : ℝ) * G (j, i)

/-- A field seen from the place `h`. -/
noncomputable def seen (C : Domain) (h : ℝ × ℝ) (φ : Point → CVec) (p : Point) : CVec := C.turn (-h) (φ (C.move h p))

/-- A gradient seen from the place `h`. -/
noncomputable def seenMat (C : Domain) (h : ℝ × ℝ) (G : Point → CMat) (p : Point) : CMat := C.turnMat (-h) (G (C.move h p))

/-- The window around the origin: `|x| < L`, and `|z| < L` in the channel. -/
def window (C : Domain) (L : ℝ) : Set Point := {p | |p.1| < L ∧ C.height p < 1 ∧ (¬ C.IsPipe → |p.2.2| < L)}

/-- Lebesgue measure on the window. -/
noncomputable def windowMeasure (C : Domain) (L : ℝ) : Measure Point := volume.restrict (C.window L)

/-- The places of a domain: one for each point of the box of periods in the long directions. The angle in the pipe has period `2π`. -/
def places : Domain → Set (ℝ × ℝ)
  | channel Lx Lz => Ioc 0 Lx ×ˢ Ioc 0 Lz
  | pipe Lx => Ioc 0 Lx ×ˢ Ioc 0 (2 * Real.pi)
  | infiniteChannel => univ
  | infinitePipe => univ ×ˢ Ioc 0 (2 * Real.pi)

/-- The measure of the places from which a given point is seen in the window. -/
noncomputable def windowVol : Domain → ℝ → ℝ
  | channel _ _, L => (2 * L) ^ 2
  | infiniteChannel, L => (2 * L) ^ 2
  | pipe _, L => 2 * L * (2 * Real.pi)
  | infinitePipe, L => 2 * L * (2 * Real.pi)

/-- The point of the box of periods that is equivalent to `p`. -/
noncomputable def wrap : Domain → Point → Point
  | channel Lx Lz, p => (Int.fract (p.1 / Lx) * Lx, p.2.1, Int.fract (p.2.2 / Lz) * Lz)
  | pipe Lx, p => (Int.fract (p.1 / Lx) * Lx, p.2)
  | infiniteChannel, p => p
  | infinitePipe, p => p

end Domain

/-- Pairs of a complex field and a gradient in the window. -/
abbrev WinPair (C : Domain) (L : ℝ) : Type := WithLp 2 (Lp CVec 2 (C.windowMeasure L) × Lp CMat 2 (C.windowMeasure L))

open Classical in
/-- The pair of a field and a gradient in the window. It is used only for square integrable ones. -/
noncomputable def winOf (C : Domain) (L : ℝ) (w : Point → CVec) (G : Point → CMat) : WinPair C L :=
  if h : MemLp w 2 (C.windowMeasure L) ∧ MemLp G 2 (C.windowMeasure L) then WithLp.toLp 2 (h.1.toLp w, h.2.toLp G) else 0

/-- Local test fields: complex, smooth, divergence free, zero near the walls and near the lateral ends of the window. -/
structure IsLocalTest (C : Domain) (L : ℝ) (φ : Point → CVec) : Prop where
  smooth : ContDiff ℝ ∞ φ
  divergence_eq_zero : ∀ p, ∑ j, gradientC φ p (j, j) = 0
  zero_near_walls : ∃ ρ < 1, ∀ p, ρ ≤ C.height p → φ p = 0
  zero_near_ends : ∃ l < L, ∀ p, l ≤ |p.1| ∨ (¬ C.IsPipe ∧ l ≤ |p.2.2|) → φ p = 0

/-! ## Local test fields applied to fields -/

/-- `∫ w · φ` over the flow region. -/
noncomputable def pairTest (C : Domain) (φ w : Point → CVec) : ℂ := ∫ p in {p | C.height p < 1}, ∑ i, w p i * φ p i

/-- The linearized operator at viscosity `ν`, applied to the field `w` with gradient `G` and tested with `φ`. -/
noncomputable def linTest (F : ShearFlow) (ν : ℝ) (φ w : Point → CVec) (G : Point → CMat) : ℂ :=
  ∫ p in {p | F.domain.height p < 1}, (-ν * ∑ ji, G p ji * gradientC φ p ji - F.base p * ∑ i, G p (0, i) * φ p i
    - (∑ j, w p j * (partialD j F.base p : ℂ)) * φ p 0 + F.rotation * (w p 1 * φ p 0 - w p 0 * φ p 1))

/-- The nonlinear term `∑ w_i conj(w'_l) ∂_l φ_i`. For a real field `w = w'` it is the convection. -/
noncomputable def convTest (C : Domain) (φ w w' : Point → CVec) : ℂ :=
  ∫ p in {p | C.height p < 1}, ∑ l, ∑ i, w p i * (starRingEnd ℂ) (w' p l) * gradientC φ p (l, i)

end ShearStability
