-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Frame

/-!
# A growing functional with a weighted kinetic energy
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem unstable_of_balance {E : EnergySystem H V} {j : H →L[ℝ] H} {J : V →L[ℝ] V} {N : V → ℝ}
    (hc : Balance E j J N) {a : ℝ}
    {ν r c : ℝ} (hr : 0 < r) (hpos : 0 < c) (Q : E.TestForm)
    (hl : ∀ v, ‖E.emb v‖ ≤ r → c * ‖v‖ ^ 2 ≤ Q.rate ν v + 2 * loss E J N a ν v)
    (hw : ∃ h : H, weight j a h < Q.val h)
    (hex : ∀ u₀, ∃ u w, E.IsSolution ν u w ∧ u 0 = u₀) :
    ¬ E.Stable ν := by
  intro st
  obtain ⟨C, hC, cub⟩ := Q.exists_cubic_bound
  let e := ‖E.emb‖ + 1
  have he : 0 < e := by unfold e; positivity
  let ρ := min r (c / ((C + 1) * e ^ 2))
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨δ, hd, stay⟩ := st.1 ρ hρ
  obtain ⟨h, hh⟩ := hw
  let d := δ / (‖h‖ + 1)
  have hd0 : 0 < d := by unfold d; positivity
  have hd1 : d * (‖h‖ + 1) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨u, w, hu, h0⟩ := hex (d • h)
  have small : ∀ t, 0 ≤ t → ‖u t‖ < ρ := stay u w hu (by
    rw [h0, norm_smul, Real.norm_eq_abs, abs_of_pos hd0]; nlinarith)
  let F : H → ℝ := fun x => Q.val x - weight j a x
  have hp : 0 < F (u 0) := by
    have hQ : Q.val (d • h) = d ^ 2 * Q.val h := by
      unfold EnergySystem.TestForm.val
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]; ring
    have hw' : weight j a (d • h) = d ^ 2 * weight j a h := by
      simp only [weight, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hd0]; ring
    dsimp only [F]
    rw [h0, hQ, hw', ← mul_sub]
    exact mul_pos (sq_pos_of_pos hd0) (sub_pos.mpr hh)
  have hlim : Tendsto (fun t => F (u t)) atTop (𝓝 0) := by
    have hf : Continuous F := Q.continuous_val.sub (by unfold weight; fun_prop)
    have hz : F 0 = 0 := by simp [F, weight, EnergySystem.TestForm.val]
    simpa only [hz, Function.comp_def] using (hf.tendsto 0).comp (st.2 u w hu)
  obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop 0).and (hlim.eventually_lt_const hp)).exists
  let f := fun x => E.lin ν (w x) (J (w x)) + N (w x)
  have hi : IntervalIntegrable f volume 0 t := hc.integrable hu le_rfl ht
  have hr' := hu.integrable_rate Q le_rfl ht
  have hc' := hu.integrable_cubic Q le_rfl ht
  have he' := hu.integrable_energy le_rfl ht
  have hm : ∫ x in (0 : ℝ)..t, 2 * (a * f x - E.energy ν (w x)) ≤
      ∫ x in (0 : ℝ)..t, Q.rate ν (w x) + Q.cubic (u x) := by
    refine intervalIntegral.integral_mono_ae_restrict ht (((hi.const_mul _).sub he').const_mul _)
      (hr'.add hc') ?_
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := 0) (b := t))]
    filter_upwards [hu.ae_lift (t := t) le_rfl, ae_restrict_mem measurableSet_Ioc] with x hx hx'
    have h₁ := small x hx'.1.le
    have h₂ := hl (w x) (by rw [hx]; exact h₁.le.trans (min_le_left _ _))
    have h₃ : C * ‖u x‖ * e ^ 2 ≤ c := by
      have h₄ := (le_div_iff₀ (by positivity : 0 < (C + 1) * e ^ 2)).mp
        (h₁.le.trans (min_le_right _ _))
      linarith [mul_nonneg (norm_nonneg (u x)) (sq_nonneg e)]
    have h₅ : ‖u x‖ ^ 2 ≤ e ^ 2 * ‖w x‖ ^ 2 := by
      rw [← hx, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((E.emb.le_opNorm _).trans ?_) 2
      exact mul_le_mul_of_nonneg_right (by unfold e; linarith) (norm_nonneg _)
    have h₆ : C * ‖u x‖ ^ 3 ≤ c * ‖w x‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖w x‖),
        mul_le_mul_of_nonneg_left h₅ (mul_nonneg hC (norm_nonneg (u x)))]
    change 2 * (a * f x - E.energy ν (w x)) ≤ Q.rate ν (w x) + Q.cubic (u x)
    change c * ‖w x‖ ^ 2 ≤ Q.rate ν (w x) + 2 * (E.energy ν (w x) - a * f x) at h₂
    linarith [(abs_le.mp (cub (u x))).1]
  have hchange : ‖j (u t)‖ ^ 2 - ‖j (u 0)‖ ^ 2 = 2 * ∫ x in (0 : ℝ)..t, f x := hc.change hu le_rfl ht
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi.const_mul _) he',
    intervalIntegral.integral_const_mul, ← hu.val_sub_val Q le_rfl ht] at hm
  dsimp only [F, weight] at ht'
  linarith [hu.energy_initial t ht, congrArg (fun x => a * x) hchange]

end ShearStability.Near

end
