-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.ChainRule
public import ShearStability.Abstract.Gronwall
public import ShearStability.Abstract.Critical

/-!
# Small solutions decay, and the radius does not depend on the viscosity (Step 2)
-/

@[expose] public section

namespace ShearStability.Abstract

open MeasureTheory Set Filter Topology

namespace EnergySystem

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V] (E : EnergySystem H V)

/-- `t₀` is a good time of the solution: the energy inequality holds from `t₀` on. -/
def IsGood (ν : ℝ) (u : ℝ → H) (w : ℝ → V) (t₀ : ℝ) : Prop :=
  0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → ‖u t‖ ^ 2 + 2 * ∫ r in t₀..t, E.energy ν (w r) ≤ ‖u t₀‖ ^ 2

theorem TestForm.continuous_val {E : EnergySystem H V} (Q : E.TestForm) : Continuous Q.val := by
  unfold TestForm.val
  exact continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_id.inner continuous_const).pow 2)

section Solution

variable {E} {ν : ℝ} {u : ℝ → H} {w : ℝ → V}

theorem IsSolution.ae_lift (hu : E.IsSolution ν u w) {s t : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ r ∂volume.restrict (Ioc s t), E.emb (w r) = u r :=
  ae_restrict_of_ae_restrict_of_subset (fun _ hx => lt_of_le_of_lt hs hx.1) hu.lift

theorem IsSolution.isGood_zero (hu : E.IsSolution ν u w) : E.IsGood ν u w 0 := ⟨le_rfl, hu.energy_initial⟩

/-- Almost every time is good, so every interval contains a good time. -/
theorem IsSolution.exists_good (hu : E.IsSolution ν u w) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ s ∈ Ioo a b, E.IsGood ν u w s := by
  have h1 : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ t, s ≤ t →
      ‖u t‖ ^ 2 + 2 * ∫ r in s..t, E.energy ν (w r) ≤ ‖u s‖ ^ 2 :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hx => lt_of_le_of_lt ha hx.1) hu.energy
  have h2 : ∀ᵐ s ∂volume.restrict (Ioo a b), s ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  have : NeBot (ae (volume.restrict (Ioo a b))) := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
    linarith
  obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
  exact ⟨s, hs2, ha.trans hs2.1.le, hs1⟩

theorem IsSolution.exists_normSq_bound (hu : E.IsSolution ν u w) (T : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ‖u t‖ ^ 2 ≤ C := by
  obtain ⟨C, hC⟩ := hu.bounded T
  exact ⟨C ^ 2, by positivity, fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hC t ht) 2⟩

/-- The representative in `V` is integrable on bounded intervals. -/
theorem IsSolution.integrable_w (hu : E.IsSolution ν u w) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable w volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  have h : IntegrableOn w (Ioc 0 t) := (hu.square_integrable t).integrable (by norm_num)
  exact h.mono_set (Ioc_subset_Ioc_left hs)

/-- A continuous function of the solution that grows at most quadratically is integrable. -/
theorem IsSolution.integrable_comp_add_one (hu : E.IsSolution ν u w) {g : H → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ h, |g h| ≤ C * (‖h‖ ^ 2 + 1)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntegrableOn (fun r => g (u r)) (Icc s t) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  obtain ⟨B, hB0, hB⟩ := hu.exists_normSq_bound t
  have hsub : Ioc s t ⊆ Ioc 0 t := Ioc_subset_Ioc_left hs
  have hmeas : AEStronglyMeasurable (fun r => g (u r)) (volume.restrict (Ioc s t)) :=
    hg.comp_aestronglyMeasurable ((hu.aestronglyMeasurable t).mono_measure (Measure.restrict_mono hsub le_rfl))
  refine Integrable.of_bound hmeas (|C| * (B + 1)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs]
  calc |g (u r)| ≤ C * (‖u r‖ ^ 2 + 1) := hC _
    _ ≤ |C| * (‖u r‖ ^ 2 + 1) := by gcongr; exact le_abs_self C
    _ ≤ |C| * (B + 1) := by gcongr; exact hB r ⟨hs.trans hr.1.le, hr.2⟩

/-- A continuous function of the solution that is bounded by the energy is integrable. -/
theorem IsSolution.integrable_comp (hu : E.IsSolution ν u w) {g : H → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ h, |g h| ≤ C * ‖h‖ ^ 2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntegrableOn (fun r => g (u r)) (Icc s t) := by
  refine hu.integrable_comp_add_one hg (C := |C|) (fun h => (hC h).trans ?_) hs hst
  have h1 : 0 ≤ ‖h‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) h1, abs_nonneg C]

theorem IsSolution.intervalIntegrable_comp (hu : E.IsSolution ν u w) {g : H → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ h, |g h| ≤ C * ‖h‖ ^ 2) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => g (u r)) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  exact hu.integrable_comp hg hC hs hst

theorem IsSolution.integrable_normSq (hu : E.IsSolution ν u w) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => ‖u r‖ ^ 2) volume s t :=
  hu.intervalIntegrable_comp (g := fun h => ‖h‖ ^ 2) (C := 1) (continuous_norm.pow 2)
    (fun h => by rw [abs_of_nonneg (by positivity), one_mul]) hs hst

/-- The energy of a solution cannot jump far up in a short time. -/
theorem IsSolution.normSq_le_two (hu : E.IsSolution ν u w) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ v, -2 * E.energy ν v ≤ C * ‖E.emb v‖ ^ 2) {s : ℝ} (hs : E.IsGood ν u w s) {t : ℝ} (hst : s ≤ t)
    (ht : t ≤ s + 1 / (2 * C + 2)) : ‖u t‖ ^ 2 ≤ 2 * ‖u s‖ ^ 2 := by
  set τ := 1 / (2 * C + 2) with hτ
  have hτ0 : 0 < τ := by positivity
  have hCτ : C * τ ≤ 1 / 2 := by
    rw [hτ, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨B, hB0, hB⟩ := hu.exists_normSq_bound (s + τ)
  set S := sSup ((fun r => ‖u r‖ ^ 2) '' Icc s (s + τ)) with hS
  have hbdd : BddAbove ((fun r => ‖u r‖ ^ 2) '' Icc s (s + τ)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hB r ⟨hs.1.trans hr.1, hr.2⟩
  have hle : ∀ r ∈ Icc s (s + τ), ‖u r‖ ^ 2 ≤ S := fun r hr => le_csSup hbdd ⟨r, hr, rfl⟩
  have hS0 : 0 ≤ S := le_trans (by positivity) (hle s ⟨le_rfl, by linarith⟩)
  have hstep : ∀ r ∈ Icc s (s + τ), ‖u r‖ ^ 2 ≤ ‖u s‖ ^ 2 + S / 2 := by
    intro r hr
    have h1 := hs.2 r hr.1
    have h2 : ∫ x in s..r, -2 * E.energy ν (w x) ≤ ∫ x in s..r, C * S := by
      refine intervalIntegral.integral_mono_ae_restrict hr.1 ((hu.integrable_energy hs.1 hr.1).const_mul _)
        intervalIntegrable_const ?_
      rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := s) (b := r))]
      filter_upwards [hu.ae_lift (t := r) hs.1, ae_restrict_mem measurableSet_Ioc] with x hx hxm
      refine (hC (w x)).trans ?_
      rw [hx]
      gcongr
      exact hle x ⟨hxm.1.le, hxm.2.trans hr.2⟩
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h2
    have h3 : (r - s) * (C * S) ≤ S / 2 := by
      have h4 : (r - s) * (C * S) ≤ τ * (C * S) := by gcongr; linarith [hr.2]
      have h5 : τ * (C * S) = (C * τ) * S := by ring
      nlinarith [mul_le_mul_of_nonneg_right hCτ hS0]
    linarith
  have hS2 : S ≤ ‖u s‖ ^ 2 + S / 2 := by
    refine csSup_le ⟨_, s, ⟨le_rfl, by linarith⟩, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    exact hstep r hr
  have := hle t ⟨hst, ht⟩
  linarith

end Solution

/-- At positive viscosity the energy of a field grows at a bounded rate. -/
theorem exists_growth_const : ∃ C, 0 ≤ C ∧ ∀ ν > 0, ∀ v, -2 * E.energy ν v ≤ C * ‖E.emb v‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := E.exists_prod_le
  refine ⟨2 * C, by positivity, fun ν hν v => ?_⟩
  have h1 : 0 ≤ ν * E.dir v v := mul_nonneg hν.le (E.dir_nonneg v)
  have h2 := (neg_le_abs _).trans (hC v)
  simp only [energy]
  linarith

/-- A solution that is small at a good time stays small and decays exponentially. The radius `r` depends on the functional
only. -/
theorem small_data_decay (Q : E.TestForm) (hQ : ∀ h, |Q.val h| ≤ ‖h‖ ^ 2 / 2) {c : ℝ} (hc : 0 < c) :
    ∃ r > 0, ∃ κ > 0, ∀ ν > 0, (∀ u, -2 * E.energy ν u + Q.rate ν u ≤ -c * ‖u‖ ^ 2) →
      ∀ u w, E.IsSolution ν u w → ∀ t₀, E.IsGood ν u w t₀ → ‖u t₀‖ ≤ r →
        ∀ t, t₀ ≤ t → ‖u t‖ ^ 2 ≤ 3 * ‖u t₀‖ ^ 2 * Real.exp (-κ * (t - t₀)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := Q.exists_cubic_bound
  obtain ⟨C, hC0, hC⟩ := E.exists_growth_const
  set e : ℝ := ‖E.emb‖ + 1 with he
  have he0 : 0 < e := by positivity
  have hemb : ∀ v, ‖E.emb v‖ ^ 2 ≤ e ^ 2 * ‖v‖ ^ 2 := by
    intro v
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((E.emb.le_opNorm v).trans ?_) 2
    gcongr; linarith
  set r₀ : ℝ := c / (2 * e ^ 2 * (C₁ + 1)) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hC₁r : C₁ * r₀ ≤ c / (2 * e ^ 2) := by
    have h1 : (C₁ + 1) * r₀ = c / (2 * e ^ 2) := by rw [hr₀]; field_simp
    nlinarith
  set κ : ℝ := c / (3 * e ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨r₀ / 4, by positivity, κ, hκ0, fun ν hν hrate u w hu t₀ ht₀ hsmall => ?_⟩
  set W : H → ℝ := fun h => ‖h‖ ^ 2 + Q.val h with hW
  have hWc : Continuous W := (continuous_norm.pow 2).add Q.continuous_val
  have hWlow : ∀ h, ‖h‖ ^ 2 / 2 ≤ W h := fun h => by
    have := neg_abs_le (Q.val h); have := hQ h; simp only [hW]; linarith
  have hWup : ∀ h, W h ≤ 3 / 2 * ‖h‖ ^ 2 := fun h => by
    have := le_abs_self (Q.val h); have := hQ h; simp only [hW]; linarith
  have hW0 : ∀ h, 0 ≤ W h := fun h => le_trans (by positivity) (hWlow h)
  have hWabs : ∀ h, |W h| ≤ 3 / 2 * ‖h‖ ^ 2 := fun h => by rw [abs_of_nonneg (hW0 h)]; exact hWup h
  -- (1) the functional decreases while the solution is small
  have hdec : ∀ s, E.IsGood ν u w s → ∀ t, s ≤ t → (∀ x ∈ Icc s t, ‖u x‖ ≤ r₀) →
      W (u t) + κ * ∫ x in s..t, W (u x) ≤ W (u s) := by
    intro s hs t hst hx
    have h1 := hs.2 t hst
    have h2 := hu.val_sub_val Q hs.1 hst
    have hi1 := hu.integrable_energy hs.1 hst
    have hi2 := hu.integrable_rate Q hs.1 hst
    have hi3 := hu.integrable_cubic Q hs.1 hst
    have hi4 : IntervalIntegrable (fun x => W (u x)) volume s t := hu.intervalIntegrable_comp hWc hWabs hs.1 hst
    have h3 : ∫ x in s..t, (-2 * E.energy ν (w x) + (Q.rate ν (w x) + Q.cubic (u x))) ≤
        ∫ x in s..t, -κ * W (u x) := by
      refine intervalIntegral.integral_mono_ae_restrict hst ((hi1.const_mul _).add (hi2.add hi3))
        (hi4.const_mul _) ?_
      rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := s) (b := t))]
      filter_upwards [hu.ae_lift (t := t) hs.1, ae_restrict_mem measurableSet_Ioc] with x hx1 hx2
      have h4 := hrate (w x)
      have h5 := hemb (w x)
      rw [hx1] at h5
      have h6 := hx x ⟨hx2.1.le, hx2.2⟩
      have h7 : Q.cubic (u x) ≤ c / (2 * e ^ 2) * ‖u x‖ ^ 2 := by
        calc Q.cubic (u x) ≤ C₁ * ‖u x‖ ^ 3 := (le_abs_self _).trans (hC₁ _)
          _ = C₁ * ‖u x‖ * ‖u x‖ ^ 2 := by ring
          _ ≤ C₁ * r₀ * ‖u x‖ ^ 2 := by gcongr
          _ ≤ c / (2 * e ^ 2) * ‖u x‖ ^ 2 := by gcongr
      have h8 : c / e ^ 2 * ‖u x‖ ^ 2 ≤ c * ‖w x‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      have h9 : κ * W (u x) ≤ c / (2 * e ^ 2) * ‖u x‖ ^ 2 := by
        calc κ * W (u x) ≤ κ * (3 / 2 * ‖u x‖ ^ 2) := by gcongr; exact hWup _
          _ = c / (2 * e ^ 2) * ‖u x‖ ^ 2 := by rw [hκ]; field_simp
      have h10 : c / e ^ 2 * ‖u x‖ ^ 2 = c / (2 * e ^ 2) * ‖u x‖ ^ 2 + c / (2 * e ^ 2) * ‖u x‖ ^ 2 := by
        field_simp; ring
      change -2 * E.energy ν (w x) + (Q.rate ν (w x) + Q.cubic (u x)) ≤ -κ * W (u x)
      linarith
    rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.add hi3), ← h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h3
    simp only [hW] at h3 ⊢
    linarith
  -- (3) the solution stays small
  set τ : ℝ := 1 / (2 * C + 2) with hτ
  have hτ0 : 0 < τ := by positivity
  have hsq : ∀ {x : ℝ}, 0 ≤ x → x ^ 2 ≤ r₀ ^ 2 → x ≤ r₀ := fun hx h => le_of_sq_le_sq h hr₀0.le
  have h0sq : ‖u t₀‖ ^ 2 ≤ r₀ ^ 2 / 16 := by
    calc ‖u t₀‖ ^ 2 ≤ (r₀ / 4) ^ 2 := by gcongr
      _ = r₀ ^ 2 / 16 := by ring
  have hstay : ∀ n : ℕ, ∀ t, t₀ ≤ t → t ≤ t₀ + n * (τ / 2) → ‖u t‖ ≤ r₀ := by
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
        exact hsq (norm_nonneg _) (by linarith [sq_nonneg r₀])
      · obtain ⟨s, hs, hgood⟩ := hu.exists_good (a := t - τ) (b := t - τ / 2) (by linarith [ht₀.1]) (by linarith)
        have h5 : s ≤ t₀ + n * (τ / 2) := by
          have := hs.2; push_cast at h2; linarith
        have h6 : t₀ ≤ s := by linarith [hs.1]
        have h7 := hdec t₀ ht₀ s h6 fun x hx => ih x hx.1 (hx.2.trans h5)
        have h8 : 0 ≤ ∫ x in t₀..s, W (u x) := intervalIntegral.integral_nonneg h6 fun x _ => hW0 _
        have h9 : ‖u s‖ ^ 2 ≤ 3 * ‖u t₀‖ ^ 2 := by
          have := hWlow (u s); have := hWup (u t₀); have := mul_nonneg hκ0.le h8; linarith
        have h10 := hu.normSq_le_two hC0 (hC ν hν) hgood (t := t) (by linarith [hs.2]) (by linarith [hs.1])
        exact hsq (norm_nonneg _) (by linarith [sq_nonneg r₀])
  have hall : ∀ t, t₀ ≤ t → ‖u t‖ ≤ r₀ := by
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

end EnergySystem

end ShearStability.Abstract
