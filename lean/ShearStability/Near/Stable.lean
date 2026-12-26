-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Near.Frame

/-!
# Decay inside a fixed ball, followed by global stability
-/

@[expose] public section

noncomputable section

namespace ShearStability.Near

open MeasureTheory Set Filter Topology Abstract
open scoped ContDiff

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem stable_of_balance {E : EnergySystem H V} {j : H →L[ℝ] H} {J : V →L[ℝ] V} {N : V → ℝ}
    (hc : Balance E j J N) (hj : ∀ h, ‖j h‖ ≤ ‖h‖) {a : ℝ} (ha : |a| ≤ 1 / 2)
    {ν r c : ℝ} (hν : 0 < ν) (hr : 0 < r) (hpos : 0 < c)
    (hl : ∀ v, ‖E.emb v‖ ≤ r → c * ‖v‖ ^ 2 ≤ loss E J N a ν v)
    (hball : ∀ u w, E.IsSolution ν u w → ∃ T, ∀ t ≥ T, ‖u t‖ ≤ r / 4) :
    E.Stable ν := by
  have hW : ∀ h, |a * ‖j h‖ ^ 2| ≤ ‖h‖ ^ 2 / 2 := by
    intro h
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖j h‖)]
    exact (mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) (hj h) 2)
      (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)
  let W := weight j a
  have hWc : Continuous W := by unfold W weight; fun_prop
  have hWlow : ∀ h, ‖h‖ ^ 2 / 2 ≤ W h := fun h => by
    dsimp [W, weight]; linarith [(abs_le.mp (hW h)).1]
  have hWup : ∀ h, W h ≤ 3 / 2 * ‖h‖ ^ 2 := fun h => by
    dsimp [W, weight]; linarith [(abs_le.mp (hW h)).2]
  have hW0 : ∀ h, 0 ≤ W h := fun h => le_trans (by positivity) (hWlow h)
  have hWabs : ∀ h, |W h| ≤ 3 / 2 * ‖h‖ ^ 2 := fun h => by rw [abs_of_nonneg (hW0 h)]; exact hWup h
  let e := ‖E.emb‖ + 1
  have he0 : 0 < e := by unfold e; positivity
  let κ := c / e ^ 2
  have hκ0 : 0 < κ := by unfold κ; positivity
  obtain ⟨C, hC0, hC⟩ := E.exists_growth_const
  have hs : ∀ u w, E.IsSolution ν u w → ∀ t₀, E.IsGood ν u w t₀ → ‖u t₀‖ ≤ r / 4 →
      ∀ t, t₀ ≤ t → ‖u t‖ ^ 2 ≤ 3 * ‖u t₀‖ ^ 2 * Real.exp (-κ * (t - t₀)) := by
    intro u w hu t₀ ht₀ hsmall
    have hdec : ∀ s, E.IsGood ν u w s → ∀ t, s ≤ t → (∀ x ∈ Icc s t, ‖u x‖ ≤ r) →
        W (u t) + κ * ∫ x in s..t, W (u x) ≤ W (u s) := by
      intro s hs t hst hx
      let f := fun x => E.lin ν (w x) (J (w x)) + N (w x)
      have hi : IntervalIntegrable f volume s t := hc.integrable hu hs.1 hst
      have he := hu.integrable_energy hs.1 hst
      have hw : IntervalIntegrable (fun x => W (u x)) volume s t :=
        hu.intervalIntegrable_comp hWc hWabs hs.1 hst
      have hmono : ∫ x in s..t, κ * W (u x) ≤
          ∫ x in s..t, 2 * (E.energy ν (w x) - a * f x) := by
        refine intervalIntegral.integral_mono_ae_restrict hst (hw.const_mul _)
          ((he.sub (hi.const_mul _)).const_mul _) ?_
        rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := s) (b := t))]
        filter_upwards [hu.ae_lift (t := t) hs.1, ae_restrict_mem measurableSet_Ioc] with x hlift xt
        have h1 := hl (w x) (by rw [hlift]; exact hx x ⟨xt.1.le, xt.2⟩)
        have h2 : ‖u x‖ ^ 2 ≤ e ^ 2 * ‖w x‖ ^ 2 := by
          rw [← hlift, ← mul_pow]
          refine pow_le_pow_left₀ (norm_nonneg _) ((E.emb.le_opNorm _).trans ?_) 2
          exact mul_le_mul_of_nonneg_right (by unfold e; linarith) (norm_nonneg _)
        have h3 : κ * ‖u x‖ ^ 2 ≤ c * ‖w x‖ ^ 2 := by
          refine (mul_le_mul_of_nonneg_left h2 hκ0.le).trans_eq ?_
          unfold κ; field_simp
        change κ * W (u x) ≤ 2 * loss E J N a ν (w x)
        linarith [mul_le_mul_of_nonneg_left (hWup (u x)) hκ0.le, mul_nonneg hκ0.le (sq_nonneg ‖u x‖)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub he (hi.const_mul _), intervalIntegral.integral_const_mul] at hmono
      have hchange : ‖j (u t)‖ ^ 2 - ‖j (u s)‖ ^ 2 = 2 * ∫ x in s..t, f x := hc.change hu hs.1 hst
      change ‖u t‖ ^ 2 + a * ‖j (u t)‖ ^ 2 + _ ≤ ‖u s‖ ^ 2 + a * ‖j (u s)‖ ^ 2
      linarith [congrArg (fun z => a * z) hchange, hs.2 t hst]
    -- (3) the solution stays small
    set τ : ℝ := 1 / (2 * C + 2) with hτ
    have hτ0 : 0 < τ := by positivity
    have hsq : ∀ {x : ℝ}, 0 ≤ x → x ^ 2 ≤ r ^ 2 → x ≤ r := fun hx h => le_of_sq_le_sq h hr.le
    have h0sq : ‖u t₀‖ ^ 2 ≤ r ^ 2 / 16 := by
      calc ‖u t₀‖ ^ 2 ≤ (r / 4) ^ 2 := by gcongr
        _ = r ^ 2 / 16 := by ring
    have hstay : ∀ n : ℕ, ∀ t, t₀ ≤ t → t ≤ t₀ + n * (τ / 2) → ‖u t‖ ≤ r := by
      intro n
      induction n with
      | zero =>
        intro t h1 h2
        have : t = t₀ := le_antisymm (by simpa using h2) h1
        rw [this]; linarith
      | succ n ih =>
        intro t h1 h2
        rcases le_or_gt t (t₀ + τ) with h3 | h3
        · have h4 := hu.normSq_le_two hC0 (hC ν hν) ht₀ h1 h3
          exact hsq (norm_nonneg _) (by linarith [sq_nonneg r])
        · obtain ⟨s, hs, hgood⟩ := hu.exists_good (a := t - τ) (b := t - τ / 2) (by linarith [ht₀.1]) (by linarith)
          have h5 : s ≤ t₀ + n * (τ / 2) := by
            have := hs.2; push_cast at h2; linarith
          have h6 : t₀ ≤ s := by linarith [hs.1]
          have h7 := hdec t₀ ht₀ s h6 fun x hx => ih x hx.1 (hx.2.trans h5)
          have h8 : 0 ≤ ∫ x in t₀..s, W (u x) := intervalIntegral.integral_nonneg h6 fun x _ => hW0 _
          have h9 : ‖u s‖ ^ 2 ≤ 3 * ‖u t₀‖ ^ 2 := by
            have := hWlow (u s); have := hWup (u t₀); have := mul_nonneg hκ0.le h8; linarith
          have h10 := hu.normSq_le_two hC0 (hC ν hν) hgood (t := t) (by linarith [hs.2]) (by linarith [hs.1])
          exact hsq (norm_nonneg _) (by linarith [sq_nonneg r])
    have hall : ∀ t, t₀ ≤ t → ‖u t‖ ≤ r := by
      intro t ht
      obtain ⟨n, hn⟩ := exists_nat_ge ((t - t₀) / (τ / 2))
      refine hstay n t ht ?_
      rw [div_le_iff₀ (by positivity)] at hn
      linarith
    -- (4) exponential decay
    intro t ht
    have hg := gronwall_jump (f := fun x => W (u x)) (t₀ := t₀) (κ := κ) (b := 0) hκ0
      (fun T => by
        rcases le_or_gt t₀ T with h | h
        · exact hu.integrable_comp hWc hWabs ht₀.1 h
        · rw [Icc_eq_empty (not_le.2 h)]; exact integrableOn_empty)
      (fun x hx => by simpa using hdec t₀ ht₀ x hx fun y hy => hall y hy.1)
      (by
        have h1 : ∀ᵐ s ∂volume.restrict (Ioi t₀), ∀ t, s ≤ t →
            ‖u t‖ ^ 2 + 2 * ∫ r in s..t, E.energy ν (w r) ≤ ‖u s‖ ^ 2 :=
          ae_restrict_of_ae_restrict_of_subset (fun x hx => lt_of_le_of_lt ht₀.1 hx) hu.energy
        filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with s hs hsm x hx
        have hs0 : t₀ ≤ s := le_of_lt hsm
        simpa using hdec s ⟨ht₀.1.trans hs0, hs⟩ x hx fun y hy => hall y (hs0.trans hy.1))
      t ht
    simp only [zero_div, sub_zero, zero_add] at hg
    have h1 := hWlow (u t)
    have h2 := hWup (u t₀)
    have h3 : 0 < Real.exp (-κ * (t - t₀)) := Real.exp_pos _
    nlinarith [mul_le_mul_of_nonneg_right h2 h3.le]
  
  refine ⟨fun ε hε => ⟨min (r / 4) (ε / 2), by positivity, fun u w hu h0 t ht => ?_⟩, fun u w hu => ?_⟩
  · have h4 := hs u w hu 0 hu.isGood_zero (h0.le.trans (min_le_left _ _)) t ht
    have h5 : Real.exp (-κ * (t - 0)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h6 : ‖u 0‖ < ε / 2 := h0.trans_le (min_le_right _ _)
    have h7 : ‖u t‖ ^ 2 ≤ 3 * ‖u 0‖ ^ 2 := h4.trans (mul_le_of_le_one_right (by positivity) h5)
    have h8 : ‖u 0‖ ^ 2 ≤ (ε / 2) ^ 2 := by gcongr
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by nlinarith)
  · obtain ⟨T, hT⟩ := hball u w hu
    obtain ⟨t₀, ht₀, hgood⟩ := hu.exists_good (a := max T 0) (b := max T 0 + 1) (le_max_right _ _) (by linarith)
    have h4 := hs u w hu t₀ hgood (hT t₀ ((le_max_left _ _).trans ht₀.1.le))
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have h5 : Tendsto (fun t : ℝ => 3 * ‖u t₀‖ ^ 2 * Real.exp (-κ * (t - t₀))) atTop (𝓝 0) := by
      have h6 : Tendsto (fun t : ℝ => -κ * (t - t₀)) atTop atBot :=
        (tendsto_atTop_add_const_right _ (-t₀) tendsto_id).const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h6).const_mul (3 * ‖u t₀‖ ^ 2)
    have h7 : Tendsto (fun t => ‖u t‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun t => by positivity)
        ((eventually_ge_atTop t₀).mono fun t ht => h4 t ht) h5
    have h8 := (Real.continuous_sqrt.tendsto 0).comp h7
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h8

end ShearStability.Near

end
