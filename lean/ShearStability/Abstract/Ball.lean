-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.Decay

/-!
# Every solution enters a small ball just above the energy limit (Lemma 4 of the paper)
-/

@[expose] public section

namespace ShearStability.Abstract

open MeasureTheory Set Filter Topology

namespace EnergySystem

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V] (E : EnergySystem H V)

/-- The mean flow `g` weakens the shear: the production is multiplied by `1 - α`, up to a small error. -/
theorem shifted_energy_lower {g : V} (hg4 : ∀ u, |E.prod u u - E.conv g (E.emb u)| ≤ E.nuE / 4 * E.dir u u)
    {α ν : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν1 : (1 - α / 4) * E.nuE ≤ ν) (v : V) :
    α * E.nuE / 2 * E.dir v v ≤ ν * E.dir v v + E.prod v v - α * E.conv g (E.emb v) := by
  have h1 : -(E.nuE * E.dir v v) ≤ E.prod v v := by
    have := E.energy_nuE_nonneg v; simp only [energy] at this; linarith
  have h2 : -(E.nuE / 4 * E.dir v v) ≤ E.prod v v - E.conv g (E.emb v) := (abs_le.1 (hg4 v)).1
  have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hα1)
  have h4 := mul_le_mul_of_nonneg_left h2 hα0.le
  have h5 := mul_le_mul_of_nonneg_right hν1 (E.dir_nonneg v)
  nlinarith

/-- The same with the dissipation of the mean flow itself: completing the square in the direction of `g`. -/
theorem shifted_energy_bound {g : V} (hg1 : ∀ u, E.prod g u = 0)
    (hg3 : ∀ (u : V) (a : ℝ), E.conv g (E.emb u + a • E.emb g) = E.conv g (E.emb u))
    (hg4 : ∀ u, |E.prod u u - E.conv g (E.emb u)| ≤ E.nuE / 4 * E.dir u u)
    {α ν : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hν1 : (1 - α / 4) * E.nuE ≤ ν) (hν2 : ν ≤ E.nuE) (u : V) :
    α * E.nuE / 4 * E.dir u u - E.nuE * α ^ 2 * E.dir g g ≤
      E.energy ν u + α * ν * E.dir u g - α * E.conv g (E.emb u) := by
  have hN := E.nuE_pos
  have hD := E.dir_nonneg g
  obtain ⟨a, v, huv, hvg⟩ : ∃ (a : ℝ) (v : V), u = v + a • g ∧ E.dir v g = 0 := by
    rcases eq_or_ne g 0 with h0 | h0
    · exact ⟨0, u, by simp, by simp [h0]⟩
    · refine ⟨E.dir u g / E.dir g g, u - (E.dir u g / E.dir g g) • g, by simp, ?_⟩
      have := (E.dir_pos h0).ne'
      simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      field_simp; ring
  have h1 := E.shifted_energy_lower hg4 hα0 hα1 hν1 v
  have hdd : E.dir u u = E.dir v v + a ^ 2 * E.dir g g := by
    rw [huv]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      E.dir_symm g v, hvg]
    ring
  have hdg : E.dir u g = a * E.dir g g := by
    rw [huv]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hvg]
    ring
  have hpp : E.prod u u = E.prod v v := by
    rw [huv]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      E.prod_symm v g, hg1]
    ring
  have hcc : E.conv g (E.emb u) = E.conv g (E.emb v) := by
    rw [huv, map_add, map_smul, hg3]
  simp only [energy]
  rw [hdd, hdg, hpp, hcc]
  have hν34 : 3 / 4 * E.nuE ≤ ν := by nlinarith
  have h2 : 0 ≤ E.dir v v := E.dir_nonneg v
  have h3 : α * E.nuE / 4 * a ^ 2 - E.nuE * α ^ 2 ≤ ν * a ^ 2 + α * ν * a := by
    have h4 : ν * a ^ 2 + α * ν * a = ν / 2 * a ^ 2 - ν / 2 * α ^ 2 + ν / 2 * (a + α) ^ 2 := by ring
    have h5 : 0 ≤ ν / 2 * (a + α) ^ 2 := by have : 0 ≤ ν := by linarith
                                            positivity
    have h6 : α * E.nuE / 4 * a ^ 2 ≤ ν / 2 * a ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg a)
      nlinarith
    have h7 : ν / 2 * α ^ 2 ≤ E.nuE * α ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg α)
      linarith
    linarith
  have h8 := mul_le_mul_of_nonneg_right h3 hD
  have h9 : 0 ≤ α * E.nuE / 4 * E.dir v v := by positivity
  nlinarith

/-- For every `r > 0` there is a range just below the critical viscosity, which depends on `r`, where every solution, however large at the beginning, has norm
at most `r` from some time on. -/
theorem eventually_small {r : ℝ} (hr : 0 < r) : ∃ δ > 0, ∀ ν, E.nuE - δ ≤ ν → ν ≤ E.nuE →
    ∀ u w, E.IsSolution ν u w → ∃ T, ∀ t, T ≤ t → ‖u t‖ ≤ r := by
  have hN := E.nuE_pos
  obtain ⟨g, hgt, hg1, hg2, hg3, hg4⟩ := E.exists_shift (E.nuE / 4) (by positivity)
  obtain ⟨c₀, hc₀, hcoer⟩ := E.dir_coercive
  set e : ℝ := ‖E.emb‖ + 1 with he
  have he0 : 0 < e := by positivity
  have hemb : ∀ v, ‖E.emb v‖ ^ 2 ≤ e ^ 2 * ‖v‖ ^ 2 := by
    intro v
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((E.emb.le_opNorm v).trans ?_) 2
    gcongr; linarith
  set D := E.dir g g with hD
  have hD0 : 0 ≤ D := E.dir_nonneg g
  set G := E.emb g with hG
  set C₄ : ℝ := 4 * e ^ 2 * D / c₀ + ‖G‖ ^ 2 with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  set M₀ : ℝ := 8 * C₄ + 4 + 2 * ‖G‖ ^ 2 with hM₀
  have hM₀0 : 0 < M₀ := by positivity
  set α : ℝ := min 1 (r ^ 2 / M₀) with hα
  have hα0 : 0 < α := lt_min one_pos (by positivity)
  have hα1 : α ≤ 1 := min_le_left _ _
  have hαr : α * M₀ ≤ r ^ 2 := by
    have := min_le_right 1 (r ^ 2 / M₀)
    rwa [← hα, le_div_iff₀ hM₀0] at this
  refine ⟨α / 4 * E.nuE, by positivity, fun ν hν1 hν2 u w hu => ?_⟩
  have hν1' : (1 - α / 4) * E.nuE ≤ ν := by linarith
  have hν0 : 0 < ν := lt_of_lt_of_le (mul_pos (by linarith) hN) hν1'
  set κ : ℝ := α * E.nuE * c₀ / (4 * e ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  set b : ℝ := E.nuE * α ^ 2 * D + κ * α ^ 2 * ‖G‖ ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  set F : H → ℝ := fun h => ‖h + α • G‖ ^ 2 / 2 with hF
  have hFc : Continuous F := ((continuous_id.add continuous_const).norm.pow 2).div_const 2
  have hF0 : ∀ h, 0 ≤ F h := fun h => by positivity
  have hFexp : ∀ h, F h = ‖h‖ ^ 2 / 2 + α * inner ℝ h G + α ^ 2 * ‖G‖ ^ 2 / 2 := by
    intro h
    simp only [hF]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hFup : ∀ h, F h ≤ ‖h‖ ^ 2 + α ^ 2 * ‖G‖ ^ 2 := by
    intro h
    have h1 := parallelogram_law_with_norm ℝ h (α • G)
    have h2 : ‖α • G‖ ^ 2 = α ^ 2 * ‖G‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [hF]
    nlinarith [mul_self_nonneg ‖h - α • G‖]
  have hFlow : ∀ h, ‖h‖ ^ 2 ≤ 4 * F h + 2 * α ^ 2 * ‖G‖ ^ 2 := by
    intro h
    have h1 := parallelogram_law_with_norm ℝ (h + α • G) (α • G)
    have h2 : ‖α • G‖ ^ 2 = α ^ 2 * ‖G‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h3 : h + α • G - α • G = h := by abel
    rw [h3] at h1
    simp only [hF]
    nlinarith [mul_self_nonneg ‖h + α • G + α • G‖]
  have hFabs : ∀ h, |F h| ≤ (1 + α ^ 2 * ‖G‖ ^ 2) * (‖h‖ ^ 2 + 1) := by
    intro h
    rw [abs_of_nonneg (hF0 h)]
    refine (hFup h).trans ?_
    have h1 : 0 ≤ α ^ 2 * ‖G‖ ^ 2 * ‖h‖ ^ 2 := by positivity
    nlinarith
  obtain ⟨Cg, hCg⟩ := E.conv_bound g hgt
  -- the differential inequality between good times
  have hdec : ∀ s, E.IsGood ν u w s → ∀ t, s ≤ t →
      F (u t) + κ * ∫ x in s..t, F (u x) ≤ F (u s) + b * (t - s) := by
    intro s hs t hst
    have h1 := hs.2 t hst
    have h2 := hu.equation g hgt s t hs.1 hst
    have hi1 := hu.integrable_energy hs.1 hst
    have hi2 : IntervalIntegrable (fun x => E.dir (w x) g) volume s t := by
      have hw := hu.integrable_w hs.1 hst
      rw [intervalIntegrable_iff] at hw ⊢
      exact (E.dir.flip g).integrable_comp hw
    have hi3 : IntervalIntegrable (fun x => E.conv g (u x)) volume s t :=
      hu.intervalIntegrable_comp (E.conv_continuous g hgt) hCg hs.1 hst
    have hi4 : IntervalIntegrable (fun x => F (u x)) volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
      exact hu.integrable_comp_add_one hFc hFabs hs.1 hst
    have hlin : ∀ x, E.lin ν (w x) g = -ν * E.dir (w x) g := by
      intro x; simp only [lin]; rw [E.prod_symm, hg1, hg2]; ring
    simp only [hlin] at h2
    rw [intervalIntegral.integral_add (hi2.const_mul _) hi3, intervalIntegral.integral_const_mul] at h2
    have h3 : ∫ x in s..t, (κ * F (u x) - b) ≤
        ∫ x in s..t, (E.energy ν (w x) + α * ν * E.dir (w x) g - α * E.conv g (u x)) := by
      refine intervalIntegral.integral_mono_ae_restrict hst ((hi4.const_mul _).sub intervalIntegrable_const)
        ((hi1.add (hi2.const_mul _)).sub (hi3.const_mul _)) ?_
      rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := s) (b := t))]
      filter_upwards [hu.ae_lift (t := t) hs.1] with x hx
      have h4 := E.shifted_energy_bound hg1 hg3 hg4 hα0 hα1 hν1' hν2 (w x)
      rw [hx] at h4
      have h5 := hemb (w x)
      rw [hx] at h5
      have h6 := hcoer (w x)
      have h7 : κ * ‖u x‖ ^ 2 ≤ α * E.nuE / 4 * E.dir (w x) (w x) := by
        calc κ * ‖u x‖ ^ 2 ≤ κ * (e ^ 2 * ‖w x‖ ^ 2) := by gcongr
          _ = α * E.nuE / 4 * (c₀ * ‖w x‖ ^ 2) := by rw [hκ]; field_simp
          _ ≤ α * E.nuE / 4 * E.dir (w x) (w x) := by gcongr
      have h8 := mul_le_mul_of_nonneg_left (hFup (u x)) hκ0.le
      change κ * F (u x) - b ≤ E.energy ν (w x) + α * ν * E.dir (w x) g - α * E.conv g (u x)
      rw [hb]
      linarith
    rw [intervalIntegral.integral_sub (hi4.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      intervalIntegral.integral_sub (hi1.add (hi2.const_mul _)) (hi3.const_mul _),
      intervalIntegral.integral_add hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, smul_eq_mul] at h3
    rw [hFexp (u t), hFexp (u s)]
    have h9 := congrArg (fun x => α * x) h2
    linarith
  have hgron := gronwall_jump (f := fun x => F (u x)) (t₀ := 0) (κ := κ) (b := b) hκ0
    (fun T => by
      rcases le_or_gt 0 T with h | h
      · exact hu.integrable_comp_add_one hFc hFabs le_rfl h
      · rw [Icc_eq_empty (not_le.2 h)]; exact integrableOn_empty)
    (fun x hx => hdec 0 hu.isGood_zero x hx)
    (by
      filter_upwards [hu.energy, ae_restrict_mem measurableSet_Ioi] with s hs hsm x hx
      exact hdec s ⟨le_of_lt hsm, hs⟩ x hx)
  have hbκ : b / κ ≤ α * C₄ := by
    have h1 : b / κ = α * (4 * e ^ 2 * D / c₀) + α ^ 2 * ‖G‖ ^ 2 := by
      rw [hb, add_div, mul_assoc κ, mul_div_cancel_left₀ _ hκ0.ne', hκ]
      field_simp
    rw [h1, hC₄, mul_add]
    have h2 : α ^ 2 ≤ α := by nlinarith
    gcongr
  have hbκ0 : 0 ≤ b / κ := by positivity
  have hlim : Tendsto (fun t : ℝ => F (u 0) * Real.exp (-κ * (t - 0))) atTop (𝓝 (F (u 0) * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
    have h1 : Tendsto (fun t : ℝ => κ * t) atTop atTop := tendsto_id.const_mul_atTop hκ0
    refine (tendsto_neg_atTop_atBot.comp h1).congr fun t => ?_
    simp
  rw [mul_zero] at hlim
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually_lt_const hα0)
  refine ⟨max T 0, fun t ht => ?_⟩
  have h1 := hgron t (le_trans (le_max_right _ _) ht)
  have h2 := hT t (le_trans (le_max_left _ _) ht)
  have h3 : 0 ≤ b / κ * Real.exp (-κ * (t - 0)) := mul_nonneg hbκ0 (Real.exp_pos _).le
  have h4 : F (u t) ≤ α * C₄ + α := by
    have h5 : (F (u 0) - b / κ) * Real.exp (-κ * (t - 0)) =
        F (u 0) * Real.exp (-κ * (t - 0)) - b / κ * Real.exp (-κ * (t - 0)) := by ring
    rw [h5] at h1
    linarith
  have h6 : ‖u t‖ ^ 2 ≤ r ^ 2 := by
    have h7 := hFlow (u t)
    have h8 : α ^ 2 * ‖G‖ ^ 2 ≤ α * ‖G‖ ^ 2 := by
      have : α ^ 2 ≤ α := by nlinarith
      gcongr
    have h9 : 0 ≤ α * C₄ := by positivity
    rw [hM₀] at hαr
    linarith
  exact le_of_sq_le_sq h6 hr.le

/-- The energy method: above the critical viscosity every solution decays exponentially. -/
theorem energy_decay {ν : ℝ} (hν : E.nuE < ν) : ∃ κ > 0, ∀ u w, E.IsSolution ν u w → ∀ t, 0 ≤ t →
    ‖u t‖ ^ 2 ≤ ‖u 0‖ ^ 2 * Real.exp (-κ * t) := by
  obtain ⟨c₀, hc₀, hcoer⟩ := E.dir_coercive
  set e : ℝ := ‖E.emb‖ + 1 with he
  have he0 : 0 < e := by positivity
  have hd : 0 < ν - E.nuE := sub_pos.2 hν
  refine ⟨2 * ((ν - E.nuE) * c₀ / e ^ 2), by positivity, fun u w hu => ?_⟩
  set κ := (ν - E.nuE) * c₀ / e ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have hlow : ∀ v, κ * ‖E.emb v‖ ^ 2 ≤ E.energy ν v := by
    intro v
    have h1 : ‖E.emb v‖ ^ 2 ≤ e ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((E.emb.le_opNorm v).trans ?_) 2
      gcongr; linarith
    have h2 : E.energy ν v = E.energy E.nuE v + (ν - E.nuE) * E.dir v v := by simp only [energy]; ring
    calc κ * ‖E.emb v‖ ^ 2 ≤ κ * (e ^ 2 * ‖v‖ ^ 2) := by gcongr
      _ = (ν - E.nuE) * (c₀ * ‖v‖ ^ 2) := by rw [hκ]; field_simp
      _ ≤ (ν - E.nuE) * E.dir v v := by gcongr; exact hcoer v
      _ ≤ E.energy ν v := by rw [h2]; linarith [E.energy_nuE_nonneg v]
  have hdec : ∀ s, E.IsGood ν u w s → ∀ t, s ≤ t →
      ‖u t‖ ^ 2 + 2 * κ * ∫ x in s..t, ‖u x‖ ^ 2 ≤ ‖u s‖ ^ 2 + 0 * (t - s) := by
    intro s hs t hst
    have h1 := hs.2 t hst
    have h2 : ∫ x in s..t, κ * ‖u x‖ ^ 2 ≤ ∫ x in s..t, E.energy ν (w x) := by
      refine intervalIntegral.integral_mono_ae_restrict hst ((hu.integrable_normSq hs.1 hst).const_mul _)
        (hu.integrable_energy hs.1 hst) ?_
      rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := s) (b := t))]
      filter_upwards [hu.ae_lift (t := t) hs.1] with x hx
      have := hlow (w x)
      rwa [hx] at this
    rw [intervalIntegral.integral_const_mul] at h2
    linarith
  intro t ht
  have h := gronwall_jump (f := fun x => ‖u x‖ ^ 2) (t₀ := 0) (κ := 2 * κ) (b := 0) (by positivity)
    (fun T => by
      rcases le_or_gt 0 T with h | h
      · exact hu.integrable_comp (g := fun h => ‖h‖ ^ 2) (C := 1) (continuous_norm.pow 2)
          (fun h => by rw [abs_of_nonneg (by positivity), one_mul]) le_rfl h
      · rw [Icc_eq_empty (not_le.2 h)]; exact integrableOn_empty)
    (fun x hx => hdec 0 hu.isGood_zero x hx)
    (by
      filter_upwards [hu.energy, ae_restrict_mem measurableSet_Ioi] with s hs hsm x hx
      exact hdec s ⟨le_of_lt hsm, hs⟩ x hx) t ht
  simpa using h

end EnergySystem

end ShearStability.Abstract
