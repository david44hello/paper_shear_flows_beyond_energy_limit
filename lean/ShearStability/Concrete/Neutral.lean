-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Defs.All

/-!
# Neutral critical fields: the equations that Theorem 2 excludes
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace ShearFlow

/-- The symmetric production form, as an integral. -/
noncomputable def productionPolar (F : ShearFlow) (f g : L2Vec F.domain) : ℝ :=
  ∫ p, (f p 0 * ∑ j, g p j * partialD j F.base p + g p 0 * ∑ j, f p j * partialD j F.base p) / 2 ∂F.domain.boxMeasure

/-- The complex field `w₁ + i w₂` of `V` solves the critical equation `ν ⟨∇w, ∇φ⟩ + P(w, φ) = 0` and is an eigenvector of `A`
with the eigenvalue `i θ`. -/
structure IsNeutral (F : ShearFlow) (ν θ : ℝ) (w₁ w₂ : Pair F.domain) : Prop where
  mem₁ : w₁ ∈ spaceV F.domain
  mem₂ : w₂ ∈ spaceV F.domain
  critical₁ : ∀ φ ∈ spaceV F.domain, ν * inner ℝ w₁.snd φ.snd + F.productionPolar w₁.fst φ.fst = 0
  critical₂ : ∀ φ ∈ spaceV F.domain, ν * inner ℝ w₂.snd φ.snd + F.productionPolar w₂.fst φ.fst = 0
  skew₁ : ∀ φ ∈ spaceV F.domain, F.skewForm w₁ φ = -θ * inner ℝ w₂.fst φ.fst
  skew₂ : ∀ φ ∈ spaceV F.domain, F.skewForm w₂ φ = θ * inner ℝ w₁.fst φ.fst

end ShearFlow

end ShearStability
