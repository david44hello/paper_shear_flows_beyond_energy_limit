-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Paper.TheoremTwo

/-!
# Uniform small absorbing ball for rotation near one half
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {X Z : ℝ}

private theorem exists_mean_shift (F : ShearFlow) (hF : F.Admissible)
    (hper : F.domain.IsPeriodic) {c : ℝ} (hc : 0 < c) :
    ∃ η > (0 : ℝ), ∃ g ∈ testV F.domain,
      ((g : Pair F.domain).fst =ᵐ[F.domain.boxMeasure] F.domain.meanFlow (F.cutProfile η)) ∧
      (∀ u, F.prodV hF hper g u = 0) ∧
      (∀ (u : spaceV F.domain) (a : ℝ),
        convPair F.domain g (embVH F.domain u + a • embVH F.domain g : spaceH F.domain) =
          convPair F.domain g (embVH F.domain u)) ∧
      ∀ u, |F.prodV hF hper u u - convPair F.domain g (embVH F.domain u)| ≤
        c * F.dirV u u := by
  obtain ⟨K, hK, hbd⟩ := F.exists_bound_cutProfile hF
  obtain ⟨η, hη, hη', hsmall⟩ :
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 48 * K * η ≤ c := by
    refine ⟨min (1 / 2) (c / (48 * K + 1)), lt_min (by norm_num) (by positivity),
      min_le_left _ _, ?_⟩
    calc
      48 * K * min (1 / 2) (c / (48 * K + 1)) ≤ (48 * K + 1) * (c / (48 * K + 1)) :=
        mul_le_mul (by linarith) (min_le_right _ _) (le_min (by norm_num) (by positivity))
          (by positivity)
      _ = c := by field_simp
  obtain ⟨G, hG, hG₁, hG₂⟩ := (F.isTestField_cut hF hper hη).exists_pair hper
  refine ⟨η, hη, ⟨G, testPairs_le_spaceV _ hG⟩, hG, hG₁,
    fun u => ?_, fun u a => ?_, fun u => ?_⟩
  · rw [ShearFlow.prodV_apply, ShearFlow.prodForm_apply,
      ← F.integral_symm_meanFlow hF hper η u.2]
    refine integral_congr_ae ?_
    filter_upwards [hG₁] with p hp
    simp only [hp]
  · rw [convPair_eq hG₂, convPair_eq hG₂]
    exact F.convection_add_meanFlow hF hper hη u.2 (G := G.fst) hG₁ a
  · rw [convPair_eq hG₂, ShearFlow.prodV_self, ShearFlow.dirV_self]
    refine (F.abs_production_sub_convection_le hF hper hη hη' hK
      (hbd η hη (by linarith)) u.2).trans ?_
    exact mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)

set_option maxHeartbeats 800000 in
private theorem uniform_ball_of_shift
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (E : EnergySystem H V) {g : V} (hgt : g ∈ E.test)
    (hg1 : ∀ u, E.prod g u = 0)
    (hg3 : ∀ (u : V) (a : ℝ), E.conv g (E.emb u + a • E.emb g) = E.conv g (E.emb u))
    (hg4 : ∀ u, |E.prod u u - E.conv g (E.emb u)| ≤ E.nuE / 4 * E.dir u u)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ ν, E.nuE - δ ≤ ν → ν ≤ E.nuE →
      ∀ A : EnergySystem H V, A.emb = E.emb → A.dir = E.dir →
        (∀ v z, A.prod v z = E.prod v z) → A.conv g = E.conv g →
        g ∈ A.test → (∀ v, A.skw v g = 0) →
        ∀ u w, A.IsSolution ν u w → ∃ T, ∀ t ≥ T, ‖u t‖ ≤ r := by
  have hN := E.nuE_pos
  obtain ⟨c₀, hc₀, hcoer⟩ := E.dir_coercive
  set e : ℝ := ‖E.emb‖ + 1 with he
  have he0 : 0 < e := by positivity
  have hemb : ∀ v, ‖E.emb v‖ ^ 2 ≤ e ^ 2 * ‖v‖ ^ 2 := by
    intro v
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((E.emb.le_opNorm v).trans ?_) 2
    gcongr
    linarith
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
  refine ⟨α / 4 * E.nuE, by positivity, ?_⟩
  intro ν hν1 hν2 A hEmb hDir hProd hConv htest hg2 u w hu
  have hν1' : (1 - α / 4) * E.nuE ≤ ν := by linarith
  have hEnergy : ∀ v, A.energy ν v = E.energy ν v := by
    intro v
    simp only [EnergySystem.energy, hDir, hProd]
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
    have h2 : ‖α • G‖ ^ 2 = α ^ 2 * ‖G‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [hF]
    nlinarith [mul_self_nonneg ‖h - α • G‖]
  have hFlow : ∀ h, ‖h‖ ^ 2 ≤ 4 * F h + 2 * α ^ 2 * ‖G‖ ^ 2 := by
    intro h
    have h1 := parallelogram_law_with_norm ℝ (h + α • G) (α • G)
    have h2 : ‖α • G‖ ^ 2 = α ^ 2 * ‖G‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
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
  have hdec : ∀ s, A.IsGood ν u w s → ∀ t, s ≤ t →
      F (u t) + κ * ∫ x in s..t, F (u x) ≤ F (u s) + b * (t - s) := by
    intro s hs t hst
    have h1 := hs.2 t hst
    have h2 := hu.equation g htest s t hs.1 hst
    have hi1 := hu.integrable_energy hs.1 hst
    simp only [hEnergy] at h1 hi1
    have hi2 : IntervalIntegrable (fun x => E.dir (w x) g) volume s t := by
      have hw := hu.integrable_w hs.1 hst
      rw [intervalIntegrable_iff] at hw ⊢
      exact (E.dir.flip g).integrable_comp hw
    have hi3 : IntervalIntegrable (fun x => E.conv g (u x)) volume s t :=
      hu.intervalIntegrable_comp (E.conv_continuous g hgt) hCg hs.1 hst
    have hi4 : IntervalIntegrable (fun x => F (u x)) volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
      exact hu.integrable_comp_add_one hFc hFabs hs.1 hst
    have hlin : ∀ x, A.lin ν (w x) g = -ν * E.dir (w x) g := by
      intro x
      rw [EnergySystem.lin, hDir, hProd, E.prod_symm, hg1, hg2, sub_zero, add_zero]
    simp only [hlin, hEmb, hConv, ← hG] at h2
    rw [intervalIntegral.integral_add (hi2.const_mul _) hi3,
      intervalIntegral.integral_const_mul] at h2
    have h3 : ∫ x in s..t, (κ * F (u x) - b) ≤
        ∫ x in s..t, (E.energy ν (w x) + α * ν * E.dir (w x) g - α * E.conv g (u x)) := by
      refine intervalIntegral.integral_mono_ae_restrict hst
        ((hi4.const_mul _).sub intervalIntegrable_const)
        ((hi1.add (hi2.const_mul _)).sub (hi3.const_mul _)) ?_
      rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := s) (b := t))]
      filter_upwards [hu.ae_lift (t := t) hs.1] with x hx
      rw [hEmb] at hx
      have h4 := E.shifted_energy_bound hg1 hg3 hg4 hα0 hα1 hν1' hν2 (w x)
      rw [hx, ← hD] at h4
      have h5 := hemb (w x)
      rw [hx] at h5
      have h6 := hcoer (w x)
      have h7 : κ * ‖u x‖ ^ 2 ≤ α * E.nuE / 4 * E.dir (w x) (w x) := by
        calc
          κ * ‖u x‖ ^ 2 ≤ κ * (e ^ 2 * ‖w x‖ ^ 2) := by gcongr
          _ = α * E.nuE / 4 * (c₀ * ‖w x‖ ^ 2) := by
            rw [hκ]
            field_simp
          _ ≤ α * E.nuE / 4 * E.dir (w x) (w x) := by gcongr
      have h8 := mul_le_mul_of_nonneg_left (hFup (u x)) hκ0.le
      change κ * F (u x) - b ≤
        E.energy ν (w x) + α * ν * E.dir (w x) g - α * E.conv g (u x)
      rw [hb]
      linarith only [h4, h7, h8]
    rw [intervalIntegral.integral_sub (hi4.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      intervalIntegral.integral_sub (hi1.add (hi2.const_mul _)) (hi3.const_mul _),
      intervalIntegral.integral_add hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, smul_eq_mul] at h3
    rw [hFexp (u t), hFexp (u s)]
    have h9 := congrArg (fun x => α * x) h2
    linarith only [h1, h3, h9]
  have hgron := gronwall_jump (f := fun x => F (u x)) (t₀ := 0) (κ := κ) (b := b) hκ0
    (fun T => by
      rcases le_or_gt 0 T with h | h
      · exact hu.integrable_comp_add_one hFc hFabs le_rfl h
      · rw [Icc_eq_empty (not_le.2 h)]
        exact integrableOn_empty)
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
  have hlim : Tendsto (fun t : ℝ => F (u 0) * Real.exp (-κ * (t - 0)))
      atTop (𝓝 (F (u 0) * 0)) := by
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

theorem uniform_ball (hX : 0 < X) (hZ : 0 < Z) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ q ν : ℝ, (couette X Z q).criticalViscosity - δ < ν →
      ν ≤ (couette X Z q).criticalViscosity → ∀ u w,
      ((couette X Z q).system (couette_admissible hX hZ q) trivial).IsSolution ν u w →
      ∃ T, ∀ t ≥ T, ‖u t‖ ≤ r := by
  let F := couette X Z (1 / 2)
  have hF : F.Admissible := couette_admissible hX hZ (1 / 2)
  have hper : F.domain.IsPeriodic := trivial
  let E := F.system hF hper
  have hN := E.nuE_pos
  obtain ⟨η, hη, g, hgt, hfield, hg1, hg3, hg4⟩ :=
    exists_mean_shift F hF hper (c := E.nuE / 4) (by positivity)
  obtain ⟨δ, hδ, hball⟩ := uniform_ball_of_shift E (g := g) hgt hg1 hg3 hg4 hr
  refine ⟨δ, hδ, ?_⟩
  intro q ν hν1 hν2 u w hu
  have hq := couette_admissible hX hZ q
  let A := (couette X Z q).system hq trivial
  have hνE : E.nuE = (couette X Z q).criticalViscosity := F.system_nuE hF hper
  rw [← hνE] at hν1 hν2
  refine hball ν hν1.le hν2 A rfl rfl ?_ rfl hgt ?_ u w hu
  · intro v z
    exact ((couette X Z q).prodForm_apply hq trivial
      (v : Pair F.domain).fst (z : Pair F.domain).fst).trans
      (F.prodForm_apply hF hper (v : Pair F.domain).fst (z : Pair F.domain).fst).symm
  · intro v
    exact ((couette X Z q).system_skw hq trivial v g).trans
      ((couette X Z q).skewForm_meanFlow hq trivial hη
        (w := (v : Pair F.domain)) v.2 (G := (g : Pair F.domain)) hfield)

end ShearStability.Near

end
