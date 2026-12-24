-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.CriticalSpace

/-!
# The quadratic functional that decreases when no critical field is a neutral wave
-/

@[expose] public section

namespace ShearStability.Abstract

open MeasureTheory Set Filter Topology

namespace EnergySystem

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V] (E : EnergySystem H V)

/-- If no critical field is an eigenvector of the skew part, then `‖u‖² + Q(u)`, with a small finite sum of squares `Q` of
test fields, decreases strictly along the linearized flow for all viscosities near `ν_E`. -/
theorem exists_decay_form (hno : ¬ E.HasNeutral) : ∃ Q : E.TestForm, (∀ h, |Q.val h| ≤ ‖h‖ ^ 2 / 2) ∧
    ∃ c > 0, ∃ δ > 0, ∀ ν, |ν - E.nuE| ≤ δ → ∀ u, -2 * E.energy ν u + Q.rate ν u ≤ -c * ‖u‖ ^ 2 := by
  obtain ⟨D⟩ := E.nonempty_criticalSpace
  obtain ⟨n, σ, ψ, -, hval, c, hc, hgap⟩ := D.exists_gap_form (K₁ := ⊥) bot_le
    (fun k hk => by
      have h1 : k = 0 := Subtype.ext ((Submodule.mem_bot ℝ).1 hk)
      rw [h1, map_zero]; exact Submodule.zero_mem _)
    (fun θ k l _ _ h1 h2 => by
      by_contra h3
      exact hno (D.hasNeutral h1 h2 (by tauto)))
  obtain ⟨φ, hφ, h1, h2⟩ := E.exists_test_near ψ
    ((eventually_sumForm_near (pair E.emb E.emb) (E.linL E.nuE) σ ψ (half_pos hc)).and
      (E.eventually_val_near σ ψ (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨Q, hQval, hQrate⟩ := E.exists_testForm σ φ hφ
  obtain ⟨C, hC, hCS⟩ := exists_sumForm_bound (pair E.emb E.emb) E.dir σ φ
  set A : ℝ := 2 * ‖E.dir‖ + C with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨Q, fun h => ?_, c / 4, by positivity, c / (4 * (A + 1)), by positivity, fun ν hν u => ?_⟩
  · rw [hQval]
    have h3 := abs_le.1 (h2 h)
    have h4 := abs_le.1 (hval h)
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  · have h3 := (abs_le.1 (h1 u)).2
    have h4 := hgap u (by simp)
    have h5 : |(ν - E.nuE) * (2 * E.dir u u + sumForm (pair E.emb E.emb) E.dir σ φ u u)| ≤ c / 4 * ‖u‖ ^ 2 := by
      have h6 : |2 * E.dir u u + sumForm (pair E.emb E.emb) E.dir σ φ u u| ≤ A * ‖u‖ ^ 2 := by
        have h7 := abs_apply_le E.dir u u
        have h8 := hCS u u
        calc _ ≤ |2 * E.dir u u| + |sumForm (pair E.emb E.emb) E.dir σ φ u u| := abs_add_le _ _
          _ ≤ 2 * (‖E.dir‖ * ‖u‖ * ‖u‖) + C * ‖u‖ * ‖u‖ := by rw [abs_mul, abs_two]; gcongr
          _ = _ := by rw [hA]; ring
      rw [abs_mul]
      calc |ν - E.nuE| * |2 * E.dir u u + sumForm (pair E.emb E.emb) E.dir σ φ u u|
          ≤ c / (4 * (A + 1)) * ((A + 1) * ‖u‖ ^ 2) := by
            gcongr
            exact h6.trans (by gcongr; linarith)
        _ = _ := by field_simp
    have h9 := (abs_le.1 h5).1
    rw [hQrate, E.sumForm_linL _ σ φ ν E.nuE]
    have h10 : E.energy ν u = E.energy E.nuE u + (ν - E.nuE) * E.dir u u := by simp only [energy]; ring
    rw [h10]
    linarith

end EnergySystem

end ShearStability.Abstract
