-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.Main

/-!
# Changing the units of the streamwise average
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Projection to the mean, projection to its streamwise component and the latter on H. -/
structure Split (E : EnergySystem H V) where
  P : V →L[ℝ] V
  J : V →L[ℝ] V
  j : H →L[ℝ] H
  pp : ∀ v, P (P v) = P v
  jj : ∀ v, J (J v) = J v
  pj : ∀ v, P (J v) = J v
  jp : ∀ v, J (P v) = J v
  pV : ∀ v w, inner ℝ (P v) w = inner ℝ v (P w)
  jV : ∀ v w, inner ℝ (J v) w = inner ℝ v (J w)
  pH : ∀ v w, inner ℝ (E.emb (P v)) (E.emb w) = inner ℝ (E.emb v) (E.emb (P w))
  jH : ∀ u h, inner ℝ (j u) h = inner ℝ u (j h)
  jEmb : ∀ v, j (E.emb v) = E.emb (J v)
  jNorm : ∀ h, ‖j h‖ ≤ ‖h‖
  pTest : ∀ v ∈ E.test, P v ∈ E.test
  jTest : ∀ v ∈ E.test, J v ∈ E.test
  pDir : ∀ v w, E.dir (P v) w = E.dir v (P w)

variable {B : EnergySystem H V}

/-- The transformation acts on the mean alone. -/
def Split.W (M : Split B) (s : ℝ) : V →L[ℝ] V := M.P + (s - 1) • M.J

/-- The equation for the mean and the dissipation on the orthogonal complement. -/
structure Rotation (B E : EnergySystem H V) (M : Split B) (s b : ℝ) : Prop where
  scale : 1 / 2 ≤ s
  factor : 1 / 2 ≤ b
  small : |s ^ 2 - 1| ≤ 1 / 2
  emb : E.emb = B.emb
  test : E.test = B.test
  forms : ∀ ν v, E.energy ν v = B.energy ν v
  uncoupled : ∀ ν v φ, E.lin ν (M.P v) (φ - M.P φ) = 0
  rescale : ∀ ν v φ, E.lin ν v (M.W s φ) = b * B.lin (ν / b) (M.W s v) φ

/-- The exact integrated change of a projected kinetic energy. -/
structure Balance (E : EnergySystem H V) (j : H →L[ℝ] H) (J : V →L[ℝ] V) (N : V → ℝ) : Prop where
  integrable : ∀ {ν u w}, E.IsSolution ν u w → ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
    IntervalIntegrable (fun r => E.lin ν (w r) (J (w r)) + N (w r)) volume s t
  change : ∀ {ν u w}, E.IsSolution ν u w → ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
    ‖j (u t)‖ ^ 2 - ‖j (u s)‖ ^ 2 = 2 * ∫ r in s..t, E.lin ν (w r) (J (w r)) + N (w r)

/-- The work left over after transport by the mean cancels. -/
def Controlled (M : Split B) (N : V → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ v, |N v| ≤ C * ‖B.emb (v - M.P v)‖ * ‖v - M.P v‖ * ‖v‖

def weight (j : H →L[ℝ] H) (a : ℝ) (h : H) : ℝ := ‖h‖ ^ 2 + a * ‖j h‖ ^ 2

def loss (E : EnergySystem H V) (J : V →L[ℝ] V) (N : V → ℝ) (a ν : ℝ) (v : V) : ℝ :=
  E.energy ν v - a * (E.lin ν v (J v) + N v)

end ShearStability.Near

end
