-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Existence.Sequence
public import ShearStability.Existence.Path
public import ShearStability.Existence.Strong
public import ShearStability.Existence.Lift
public import ShearStability.Existence.Equation
public import ShearStability.Existence.Energy

/-!
# Existence of solutions of an energy system
-/

@[expose] public section

namespace ShearStability.Existence

open MeasureTheory Set Filter Topology

open Abstract

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [TopologicalSpace.SeparableSpace V] {E : EnergySystem H V}


/-- **Every initial state has a solution.** -/
theorem exists_solution (G : Frame E) {ν : ℝ} (hν : 0 < ν) (u₀ : H) : ∃ u w, E.IsSolution ν u w ∧ u 0 = u₀ := by
  obtain ⟨v₁, h₁⟩ := exists_approx G hν u₀
  obtain ⟨φ, hφ, u, hu₁⟩ := h₁.exists_path hν
  have h₂ := h₁.subseq hφ
  obtain ⟨M, hM⟩ := h₂.exists_bound hν
  have hstrong : ∀ T, 0 ≤ T → Tendsto (fun k => ∫ r in (0 : ℝ)..T, ‖E.emb (v₁ (φ k) r) - u r‖ ^ 2) atTop (𝓝 0) := fun T hT =>
    tendsto_strong E.emb_compact G.dense_span hT (fun k => (h₂.continuous k).mono Icc_subset_Ici_self) (fun h => (hu₁.weakly_continuous h).mono Icc_subset_Ici_self)
      (fun k => (hM T hT k).1) (fun k => (hM T hT k).2) fun t ht => hu₁.weak t ht.1
  obtain ⟨ψ, hψ, w, hlift, hw, hlin, hlow⟩ := exists_lift (A := E.emb) h₂.continuous (fun T hT k => (hM T hT k).2) hstrong hu₁.weakly_continuous hu₁.bounded
  have h₃ := h₂.subseq hψ
  have hu := hu₁.subseq hψ
  have hs := fun T hT => (hstrong T hT).comp hψ.tendsto_atTop
  obtain ⟨e₁, e₂⟩ := limit_energy hν h₃ hu hs hlift hw hlow
  exact ⟨u, w, ⟨hu.weakly_continuous, hu.bounded, limit_initial hν hu hlift hw e₁, hlift, hw, limit_equation hν h₃ hu hs hlift hw hlin, e₁, e₂⟩, hu.start⟩

end ShearStability.Existence
