-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

/-!
# Volterra estimates on an interval

Let `E ≥ 0` be integrable on `[l, r]`, let `x ∈ [l, r]` and `W y = ∫_x^y E`. Bounds of the form `|F| ≤ C E` or `|F| ≤ C |W|`
almost everywhere are written as `F =O[lineAe l r] E` and `F =O[lineAe l r] W`. Antiderivatives of such `F` are bounded by
`W`. If `E` itself is bounded by `W`, then `E` is zero almost everywhere.
-/

@[expose] public section

namespace ShearStability.Mode

open MeasureTheory Set Filter Topology Asymptotics

/-- The filter of the subsets of full measure in `(l, r)`. -/
noncomputable abbrev lineAe (l r : ℝ) : Filter ℝ := ae (volume.restrict (Ioo l r))

/-- Gronwall's lemma to the right of the base point. -/
theorem ae_eq_zero_of_le_integral_right {E : ℝ → ℝ} (hE : Integrable E) (h0 : ∀ y, 0 ≤ E y) {x r C : ℝ}
    (h : ∀ᵐ y, y ∈ Ioo x r → E y ≤ C * ∫ t in x..y, E t) : ∀ᵐ y, y ∈ Ioo x r → E y = 0 := by
  let J : ℝ → ℝ := fun y => ∫ t in x..y, E t
  have hJc : Continuous J := intervalIntegral.continuous_primitive (fun _ _ => hE.intervalIntegrable) x
  have hJ0 : ∀ y, x ≤ y → 0 ≤ J y := fun y hy => intervalIntegral.integral_nonneg hy fun t _ => h0 t
  have hUd : ∀ y, HasDerivAt (fun y => ∫ t in x..y, J t) (J y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hJc.intervalIntegrable _ _)
      hJc.aestronglyMeasurable.stronglyMeasurableAtFilter hJc.continuousAt
  have hJU : ∀ y ∈ Icc x r, J y ≤ C * ∫ t in x..y, J t := fun y hy => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict hy.1 hE.intervalIntegrable
      ((hJc.const_mul C).intervalIntegrable _ _) ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    filter_upwards [h] with t ht ht'
    exact ht ⟨ht'.1, ht'.2.trans_le hy.2⟩
  have hU : ∀ y ∈ Icc x r, ∫ t in x..y, J t = 0 := fun y hy => by
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun y => ∫ t in x..y, J t) (f' := J) (δ := 0) (K := |C|)
      (ε := 0) (a := x) (b := r) (fun y _ => (hUd y).continuousAt.continuousWithinAt)
      (fun y _ => (hUd y).hasDerivWithinAt) (by simp) (fun y hy => by
        rw [Real.norm_of_nonneg (hJ0 y hy.1), add_zero]
        refine (hJU y ⟨hy.1, hy.2.le⟩).trans ((le_abs_self _).trans ?_)
        rw [abs_mul, Real.norm_eq_abs]) y hy
    rw [gronwallBound_ε0_δ0] at this
    exact norm_le_zero_iff.1 this
  filter_upwards [h] with y hy hy'
  have h1 : J y ≤ 0 := by simpa [hU y (Ioo_subset_Icc_self hy')] using hJU y (Ioo_subset_Icc_self hy')
  have h2 : J y = 0 := le_antisymm h1 (hJ0 y hy'.1.le)
  have h3 := hy hy'
  change E y ≤ C * J y at h3
  rw [h2, mul_zero] at h3
  exact le_antisymm h3 (h0 y)

/-- Gronwall's lemma to the left of the base point. -/
theorem ae_eq_zero_of_le_integral_left {E : ℝ → ℝ} (hE : Integrable E) (h0 : ∀ y, 0 ≤ E y) {l x C : ℝ}
    (h : ∀ᵐ y, y ∈ Ioo l x → E y ≤ C * ∫ t in y..x, E t) : ∀ᵐ y, y ∈ Ioo l x → E y = 0 := by
  have hq := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  have h1 : ∀ᵐ y, y ∈ Ioo (-x) (-l) → E (-y) = 0 := by
    refine ae_eq_zero_of_le_integral_right (E := fun y => E (-y)) (C := C) hE.comp_neg (fun y => h0 _) ?_
    filter_upwards [hq.ae h] with y hy hy'
    have := hy ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
    rwa [intervalIntegral.integral_comp_neg, neg_neg]
  filter_upwards [hq.ae h1] with y hy hy'
  simpa using hy ⟨by linarith [hy'.2], by linarith [hy'.1]⟩

section

variable {E : ℝ → ℝ} {l r x : ℝ}

theorem intervalIntegrable_of_Icc' {G : Type*} [NormedAddCommGroup G] {F : ℝ → G} (hF : IntegrableOn F (Icc l r)) {y z : ℝ}
    (hy : y ∈ Icc l r) (hz : z ∈ Icc l r) : IntervalIntegrable F volume y z := by
  rw [intervalIntegrable_iff]
  exact hF.mono_set (uIoc_subset_uIcc.trans (ordConnected_Icc.uIcc_subset hy hz))

theorem ae_restrict_uIoc {p : ℝ → Prop} (h : ∀ᶠ y in lineAe l r, p y) {y z : ℝ} (hy : y ∈ Icc l r) (hz : z ∈ Icc l r) :
    ∀ᵐ t ∂volume.restrict (uIoc y z), p t := by
  have h' : ∀ᵐ t ∂volume.restrict (Icc l r), p t := by rwa [← restrict_Ioo_eq_restrict_Icc]
  exact ae_mono (Measure.restrict_mono (uIoc_subset_uIcc.trans (ordConnected_Icc.uIcc_subset hy hz)) le_rfl) h'

/-- The antiderivative of a function bounded by `E` is bounded by the antiderivative of `E`. -/
theorem isBigO_integral {F : ℝ → ℂ} (hE : IntegrableOn E (Icc l r)) (h0 : ∀ y, 0 ≤ E y) (hx : x ∈ Icc l r)
    (hF : F =O[lineAe l r] E) : (fun y => ∫ t in x..y, F t) =O[lineAe l r] fun y => ∫ t in x..y, E t := by
  obtain ⟨C, hC⟩ := hF.bound
  refine IsBigO.of_bound |C| ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => ?_))
  have hy' := Ioo_subset_Icc_self hy
  have h1 : ‖∫ t in x..y, F t‖ ≤ |∫ t in x..y, C * E t| := by
    refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_ ((intervalIntegrable_of_Icc' hE hx hy').const_mul C)
    filter_upwards [ae_restrict_uIoc hC hx hy'] with t ht
    rwa [Real.norm_of_nonneg (h0 t)] at ht
  rwa [intervalIntegral.integral_const_mul, abs_mul] at h1

/-- The antiderivative of a function bounded by the antiderivative of `E` is bounded by it, too. -/
theorem isBigO_integral_integral {F : ℝ → ℂ} (hE : IntegrableOn E (Icc l r)) (h0 : ∀ y, 0 ≤ E y) (hx : x ∈ Icc l r)
    (hF : F =O[lineAe l r] fun y => ∫ t in x..y, E t) :
    (fun y => ∫ t in x..y, F t) =O[lineAe l r] fun y => ∫ t in x..y, E t := by
  obtain ⟨C, hC⟩ := hF.bound
  refine IsBigO.of_bound (|C| * (r - l)) ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => ?_))
  have hy' := Ioo_subset_Icc_self hy
  have h1 : ‖∫ t in x..y, F t‖ ≤ |C| * ‖∫ t in x..y, E t‖ * |y - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_uIoc).1 (ae_restrict_uIoc hC hx hy')] with t ht ht'
    refine (ht ht').trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine intervalIntegral.abs_integral_mono_interval ?_ (ae_of_all _ h0) (intervalIntegrable_of_Icc' hE hx hy')
    exact uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc (uIoc_subset_uIcc ht'))
  refine h1.trans ?_
  have h2 : |y - x| ≤ r - l := abs_sub_le_iff.2 ⟨by linarith [hy'.2, hx.1], by linarith [hy'.1, hx.2]⟩
  calc |C| * ‖∫ t in x..y, E t‖ * |y - x| ≤ |C| * ‖∫ t in x..y, E t‖ * (r - l) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = |C| * (r - l) * ‖∫ t in x..y, E t‖ := by ring

/-- A nonnegative function bounded by its own antiderivative vanishes almost everywhere. -/
theorem ae_eq_zero_of_isBigO_integral (hE : IntegrableOn E (Icc l r)) (h0 : ∀ y, 0 ≤ E y) (hx : x ∈ Icc l r)
    (h : E =O[lineAe l r] fun y => ∫ t in x..y, E t) : ∀ᵐ y, y ∈ Ioo l r → E y = 0 := by
  obtain ⟨C, hC⟩ := h.bound
  have hC' := (ae_restrict_iff' measurableSet_Ioo).1 hC
  let E₁ : ℝ → ℝ := (Icc l r).indicator E
  have hE₁ : Integrable E₁ := (integrable_indicator_iff measurableSet_Icc).2 hE
  have h0₁ : ∀ y, 0 ≤ E₁ y := fun y => indicator_nonneg (fun t _ => h0 t) y
  have heq : ∀ y ∈ Icc l r, E₁ y = E y := fun y hy => indicator_of_mem hy E
  have hint : ∀ y ∈ Icc l r, ∀ z ∈ Icc l r, ∫ t in y..z, E₁ t = ∫ t in y..z, E t := fun y hy z hz =>
    intervalIntegral.integral_congr fun t ht => heq t (ordConnected_Icc.uIcc_subset hy hz ht)
  have hR : ∀ᵐ y, y ∈ Ioo x r → E₁ y = 0 := by
    refine ae_eq_zero_of_le_integral_right (C := C) hE₁ h0₁ ?_
    filter_upwards [hC'] with y hy hy'
    have hyI : y ∈ Icc l r := ⟨hx.1.trans hy'.1.le, hy'.2.le⟩
    have := hy ⟨hx.1.trans_lt hy'.1, hy'.2⟩
    rwa [Real.norm_of_nonneg (h0 y), Real.norm_of_nonneg (intervalIntegral.integral_nonneg hy'.1.le fun t _ => h0 t),
      ← heq y hyI, ← hint x hx y hyI] at this
  have hL : ∀ᵐ y, y ∈ Ioo l x → E₁ y = 0 := by
    refine ae_eq_zero_of_le_integral_left (C := C) hE₁ h0₁ ?_
    filter_upwards [hC'] with y hy hy'
    have hyI : y ∈ Icc l r := ⟨hy'.1.le, hy'.2.le.trans hx.2⟩
    have := hy ⟨hy'.1, hy'.2.trans_le hx.2⟩
    rwa [Real.norm_of_nonneg (h0 y), intervalIntegral.integral_symm, norm_neg,
      Real.norm_of_nonneg (intervalIntegral.integral_nonneg hy'.2.le fun t _ => h0 t),
      ← heq y hyI, ← hint y hyI x hx] at this
  have hne : ∀ᵐ y : ℝ, y ≠ x := by simp [ae_iff]
  filter_upwards [hR, hL, hne] with y h1 h2 h3 hy
  rw [← heq y (Ioo_subset_Icc_self hy)]
  rcases lt_or_gt_of_ne h3 with h4 | h4
  · exact h2 ⟨hy.1, h4⟩
  · exact h1 ⟨h4, hy.2⟩

/-- A factor that is continuous on `[l, r]` does not change a bound. -/
theorem isBigO_mul_left {k F : ℝ → ℂ} {w : ℝ → ℝ} (hk : ContinuousOn k (Icc l r)) (hF : F =O[lineAe l r] w) :
    (fun y => k y * F y) =O[lineAe l r] w := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  have h1 : k =O[lineAe l r] fun _ => (1 : ℝ) :=
    IsBigO.of_bound C ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => by
      simpa using hC y (Ioo_subset_Icc_self hy)))
  simpa using h1.mul hF

end

end ShearStability.Mode
