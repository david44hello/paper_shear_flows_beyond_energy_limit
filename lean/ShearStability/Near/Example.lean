-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Coupling
public import ShearStability.Numbers.EnergyBound
public import ShearStability.Existence.LerayHopf

/-!
# A family of boxes meeting the hypothesis of Theorem 4
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

private theorem production_lower (X Z : ℝ) (w : L2Vec (D X Z)) :
    -‖w‖ ^ 2 ≤ (couette X Z (1 / 2)).production w := by
  have hd : ∀ (j : Fin 3) (p : Point), partialD j (fun p : Point => p.2.1) p = if j = 1 then 1 else 0 := by
    intro j p
    have h1 : HasFDerivAt (fun p : Point => p.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    rw [partialD, h1.fderiv]
    fin_cases j <;> simp [axis]
  have he : (couette X Z (1 / 2)).production w = ∫ p, w p 0 * w p 1 ∂(D X Z).boxMeasure := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change w p 0 * (∑ j, w p j * partialD j (fun p : Point => p.2.1) p) = _
    simp [hd]
  rw [he, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_neg]
  refine integral_mono (L2.integrable_inner (𝕜 := ℝ) w w).neg
    ((memLp_component w 0).integrable_mul (memLp_component w 1)) fun p => ?_
  change -inner ℝ (w p) (w p) ≤ w p 0 * w p 1
  rw [real_inner_self_eq_norm_sq]
  apply (abs_le.mp ?_).1
  rw [abs_mul, pow_two]
  exact mul_le_mul (abs_component_le _ _) (abs_component_le _ _) (abs_nonneg _) (norm_nonneg _)

/-- Every critical field is independent of x when the spanwise period is 1.2π and the streamwise period is at most 1/20. -/
theorem short_box {X : ℝ} (hX : 0 < X) (hX' : X ≤ 1 / 20) :
    ∀ v ∈ (couette X (1.2 * Real.pi) (1 / 2)).criticalFields,
      (couette X (1.2 * Real.pi) (1 / 2)).StreamwiseIndependent v := by
  let Z := 1.2 * Real.pi
  have hZ : 0 < Z := by unfold Z; positivity
  let F := couette X Z (1 / 2)
  have had : F.Admissible := couette_admissible hX hZ _
  let B := system hX hZ (1 / 2)
  obtain ⟨A⟩ := exists_average hX hZ
  obtain ⟨hpp, -⟩ := A.properties hX hZ
  intro v hv
  let k : Grad X Z := ⟨v, hv.1⟩
  have hk : k ∈ B.critical := (F.mem_system_critical had trivial k).mpr hv
  let y := k - A.P k
  have hsk : ∀ w, B.skw (A.P k) w = 0 := fun w =>
    (F.system_skw had trivial (A.P k) w).trans (couette_skewForm_eq_zero (A.independent hX hZ k) _)
  have hzero : B.energy B.nuE y = 0 := by
    have hz : B.lin B.nuE (A.P k) y = 0 := uncoupled hX hZ A _ _ k k
    have hky : B.lin B.nuE k y = 0 := by
      rw [B.lin_critical hk, B.skw_skew]
      have hy : B.skw y k = B.skw k k - B.skw (A.P k) k := by
        unfold y; rw [map_sub]; rfl
      rw [hy, hsk, B.skw_self]; ring
    have h := B.lin_self B.nuE y
    have hy : B.lin B.nuE y y = B.lin B.nuE k y - B.lin B.nuE (A.P k) y := by
      simp only [← B.linCLM_apply, show y = k - A.P k from rfl, map_sub, ContinuousLinearMap.sub_apply]
      ring
    rw [hy, hky, hz] at h
    linarith
  have hy : A.P y = 0 := by simp [y, hpp]
  have hu := A.fluctuation hX hZ y
  rw [hy, sub_zero] at hu
  have hn : 1 < 41463 / 2000 * F.criticalViscosity := one_lt_criticalViscosity_couette X hX
  have he : F.energyForm F.criticalViscosity y.val = 0 := by
    have h : B.energy B.nuE y = F.energyForm F.criticalViscosity y.val := by
      exact (F.system_energy had trivial B.nuE y).trans
        (congrArg (fun n => F.energyForm n y.val) (F.system_nuE had trivial))
    exact h.symm.trans hzero
  have h₁ := production_lower X Z y.val.fst
  have h₂ := norm_sq_le_snd (D := D X Z) ⟨hX,hZ⟩ trivial y.2
  change ‖y.val.fst‖ ^ 2 ≤ X ^ 2 * ‖y‖ ^ 2 at hu
  change -‖y.val.fst‖ ^ 2 ≤ F.production y.val.fst at h₁
  change 1 / 5 * ‖y‖ ^ 2 ≤ ‖y.val.snd‖ ^ 2 at h₂
  unfold ShearFlow.energyForm at he
  have hz : y = 0 := by
    by_contra h
    have hpos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h)
    have hlt : X ^ 2 < F.criticalViscosity * (1 / 5) := by nlinarith
    linarith! only [he, hu, h₁, mul_lt_mul_of_pos_right hlt hpos,
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ F.criticalViscosity by linarith)]
  have h := A.independent hX hZ k
  rw [← sub_eq_zero.mp hz] at h
  exact h

end ShearStability.Near

end
