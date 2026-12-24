-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Modes

/-!
# Wavevectors without a certificate of their own

Large wave numbers need no certificate. A certificate for one viscosity, one production and one pair of weights serves for others too, and by symmetry the wave numbers
can be taken nonnegative.
-/

@[expose] public section

namespace ShearStability.Cert

open MeasureTheory Set Complex
open scoped ComplexConjugate Interval

variable {ν a : ℝ} {m : ℤ} {T Sx Sp : ℝ → ℝ} {U V W : ℝ → ℂ}

/-- The dissipation in `radForm`. -/
noncomputable def radDir (a : ℝ) (m : ℤ) (U V W : ℝ → ℂ) (r : ℝ) : ℝ :=
  ‖r * deriv U r‖ ^ 2 + ‖r * deriv V r‖ ^ 2 + ‖r * deriv W r‖ ^ 2 + m ^ 2 * ‖U r‖ ^ 2 + ‖m * V r + W r‖ ^ 2 + ‖m * W r + V r‖ ^ 2 +
    a ^ 2 * r ^ 2 * (‖U r‖ ^ 2 + ‖V r‖ ^ 2 + ‖W r‖ ^ 2)

/-- The other terms, divided by `r²`. -/
noncomputable def radRest (T Sx Sp : ℝ → ℝ) (U V W : ℝ → ℂ) (r : ℝ) : ℝ := T r * (U r * conj (V r)).re - Sx r * ‖U r‖ ^ 2 - Sp r * (‖V r‖ ^ 2 + ‖W r‖ ^ 2)

theorem radForm_eq (r : ℝ) : radForm ν T Sx Sp a m U V W r = ν * radDir a m U V W r + r ^ 2 * radRest T Sx Sp U V W r := rfl

theorem radDir_nonneg (r : ℝ) : 0 ≤ radDir a m U V W r := by unfold radDir; positivity

theorem integral_nonneg_of_Ioo {D : ℝ → ℝ} (h : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ D r) : 0 ≤ ∫ r in (0 : ℝ)..1, D r := by
  refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr => h r hr

theorem abs_re_mul_le (z w : ℂ) : |(z * conj w).re| ≤ 1 / 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  have h := abs_re_le_norm (z * conj w)
  rw [norm_mul, RCLike.norm_conj] at h
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

/-- **Large wave numbers.** -/
theorem modePos_large {M : ℝ} (hν : 0 ≤ ν) (hx : ∀ r ∈ Ioo (0 : ℝ) 1, |T r| / 2 + Sx r ≤ M) (hp : ∀ r ∈ Ioo (0 : ℝ) 1, |T r| / 2 + Sp r ≤ M)
    (hM : M ≤ ν * ((|(m : ℝ)| - 1) ^ 2 + a ^ 2)) (hm : |(m : ℝ)| = 0 → M ≤ ν * a ^ 2) : ModePos ν T Sx Sp a m := by
  intro U V W D _ _ h
  refine integral_nonneg_of_Ioo fun r hr => ?_
  refine nonneg_of_mul_nonneg_right ?_ hr.1
  rw [h r hr, radForm_eq]
  have hr2 : 0 < r ^ 2 := pow_pos hr.1 2
  have hr1 : r ^ 2 ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
  -- the dissipation
  have d1 : (|(m : ℝ)| - 1) ^ 2 * (‖V r‖ ^ 2 + ‖W r‖ ^ 2) ≤ ‖m * V r + W r‖ ^ 2 + ‖m * W r + V r‖ ^ 2 := by
    have e : ‖m * V r + W r‖ ^ 2 + ‖m * W r + V r‖ ^ 2 = ((m : ℝ) ^ 2 + 1) * (‖V r‖ ^ 2 + ‖W r‖ ^ 2) + 4 * m * (V r * conj (W r)).re := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
      simp only [normSq_apply, add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, conj_re, conj_im]; ring
    have k := abs_re_mul_le (V r) (W r)
    have k2 : -(4 * |(m : ℝ)| * (1 / 2 * (‖V r‖ ^ 2 + ‖W r‖ ^ 2))) ≤ 4 * m * (V r * conj (W r)).re := by
      have k3 := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 4 * |(m : ℝ)|)
      have k4 := neg_abs_le (4 * (m : ℝ) * (V r * conj (W r)).re)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at k4
      linarith
    have k5 : |(m : ℝ)| ^ 2 = (m : ℝ) ^ 2 := sq_abs _
    rw [e]; nlinarith
  have d2 : (|(m : ℝ)| - 1) ^ 2 * ‖U r‖ ^ 2 ≤ m ^ 2 * ‖U r‖ ^ 2 ∨ |(m : ℝ)| = 0 := by
    by_cases h0 : m = 0
    · right; simp [h0]
    · left
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (m : ℝ)]; nlinarith
  have hU := sq_nonneg ‖U r‖
  have hVW : 0 ≤ ‖V r‖ ^ 2 + ‖W r‖ ^ 2 := by positivity
  have s1 := sq_nonneg ‖(r : ℂ) * deriv U r‖
  have s2 := sq_nonneg ‖(r : ℂ) * deriv V r‖
  have s3 := sq_nonneg ‖(r : ℂ) * deriv W r‖
  have hM' : r ^ 2 * M ≤ ν * ((|(m : ℝ)| - 1) ^ 2 + a ^ 2 * r ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hM hr2.le
    have h2 : r ^ 2 * (ν * (|(m : ℝ)| - 1) ^ 2) ≤ 1 * (ν * (|(m : ℝ)| - 1) ^ 2) := mul_le_mul_of_nonneg_right hr1 (by positivity)
    linarith
  have hMU : r ^ 2 * M * ‖U r‖ ^ 2 ≤ ν * (m ^ 2 * ‖U r‖ ^ 2 + a ^ 2 * r ^ 2 * ‖U r‖ ^ 2) := by
    rcases d2 with d2 | d2
    · have h1 := mul_le_mul_of_nonneg_right hM' hU
      have h2 := mul_le_mul_of_nonneg_left d2 hν
      linarith
    · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm d2) hr2.le) hU
      have h2 : 0 ≤ ν * (m ^ 2 * ‖U r‖ ^ 2) := by positivity
      linarith
  have hMV := mul_le_mul_of_nonneg_right hM' hVW
  have hd := mul_le_mul_of_nonneg_left d1 hν
  -- the product
  have p1 : -(|T r| * (1 / 2 * (‖U r‖ ^ 2 + ‖V r‖ ^ 2))) ≤ T r * (U r * conj (V r)).re := by
    have k := mul_le_mul_of_nonneg_left (abs_re_mul_le (U r) (V r)) (abs_nonneg (T r))
    rw [← abs_mul] at k
    linarith [neg_abs_le (T r * (U r * conj (V r)).re)]
  have p2 := mul_le_mul_of_nonneg_right (hx r hr) hU
  have p3 := mul_le_mul_of_nonneg_right (hp r hr) hVW
  have p4 : 0 ≤ |T r| / 2 * ‖W r‖ ^ 2 := by positivity
  have p5 : -(M * ‖U r‖ ^ 2 + M * (‖V r‖ ^ 2 + ‖W r‖ ^ 2)) ≤ radRest T Sx Sp U V W r := by unfold radRest; linarith
  have p6 := mul_le_mul_of_nonneg_left p5 hr2.le
  have p7 : ν * (m ^ 2 * ‖U r‖ ^ 2 + (‖m * V r + W r‖ ^ 2 + ‖m * W r + V r‖ ^ 2) + a ^ 2 * r ^ 2 * (‖U r‖ ^ 2 + (‖V r‖ ^ 2 + ‖W r‖ ^ 2))) ≤ ν * radDir a m U V W r :=
    mul_le_mul_of_nonneg_left (by unfold radDir; linarith) hν
  linarith

/-- **Other viscosities, productions and weights.** -/
theorem ModePos.mono (h : ModePos ν T Sx Sp a m) {ν' : ℝ} {T' Sx' Sp' : ℝ → ℝ} (hν : ν ≤ ν') (hν' : 0 < ν') (cT : Continuous T) (cx : Continuous Sx) (cp : Continuous Sp)
    (cT' : Continuous T') (cx' : Continuous Sx') (cp' : Continuous Sp') (hx : ∀ r ∈ Ioo (0 : ℝ) 1, |T' r - T r| / 2 + Sx' r ≤ Sx r)
    (hp : ∀ r ∈ Ioo (0 : ℝ) 1, |T' r - T r| / 2 + Sp' r ≤ Sp r) : ModePos ν' T' Sx' Sp' a m := by
  intro U V W D' hX hD' h'
  have cU := hX.smooth_U.continuous
  have cV := hX.smooth_V.continuous
  have cW := hX.smooth_W.continuous
  have cR : ∀ {T Sx Sp : ℝ → ℝ}, Continuous T → Continuous Sx → Continuous Sp → Continuous (radRest T Sx Sp U V W) := fun cT cx cp => by
    unfold radRest
    exact ((cT.mul (continuous_re.comp (cU.mul (continuous_conj.comp cV)))).sub (cx.mul (cU.norm.pow 2))).sub (cp.mul ((cV.norm.pow 2).add (cW.norm.pow 2)))
  have c1 := cR cT cx cp
  have c2 := cR cT' cx' cp'
  set D : ℝ → ℝ := fun r => ν / ν' * (D' r - r * radRest T' Sx' Sp' U V W r) + r * radRest T Sx Sp U V W r with hD
  have cD : ContinuousOn D (Icc 0 1) := (continuousOn_const.mul (hD'.sub (continuous_id.mul c2).continuousOn)).add (continuous_id.mul c1).continuousOn
  have e : ∀ r ∈ Ioo (0 : ℝ) 1, r * D r = radForm ν T Sx Sp a m U V W r := fun r hr => by
    have h1 := h' r hr
    rw [radForm_eq] at h1 ⊢
    have h2 : r * D r = ν / ν' * (r * D' r - r ^ 2 * radRest T' Sx' Sp' U V W r) + r ^ 2 * radRest T Sx Sp U V W r := by simp only [hD]; ring
    rw [h2, h1]; field_simp; ring
  have h0 := h U V W D hX cD e
  have key : 0 ≤ ∫ r in (0 : ℝ)..1, (D' r - D r) := integral_nonneg_of_Ioo fun r hr => by
    refine nonneg_of_mul_nonneg_right ?_ hr.1
    rw [mul_sub, h' r hr, e r hr, radForm_eq, radForm_eq]
    have k1 := mul_nonneg (sub_nonneg.2 hν) (radDir_nonneg (a := a) (m := m) (U := U) (V := V) (W := W) r)
    have k2 : 0 ≤ radRest T' Sx' Sp' U V W r - radRest T Sx Sp U V W r := by
      have q1 := mul_le_mul_of_nonneg_left (abs_re_mul_le (U r) (V r)) (abs_nonneg (T' r - T r))
      rw [← abs_mul] at q1
      have q2 := neg_abs_le ((T' r - T r) * (U r * conj (V r)).re)
      have q3 := mul_le_mul_of_nonneg_right (hx r hr) (sq_nonneg ‖U r‖)
      have q4 := mul_le_mul_of_nonneg_right (hp r hr) (by positivity : 0 ≤ ‖V r‖ ^ 2 + ‖W r‖ ^ 2)
      have q5 : 0 ≤ |T' r - T r| / 2 * ‖W r‖ ^ 2 := by positivity
      unfold radRest; linarith
    have k3 := mul_nonneg (sq_nonneg r) k2
    linarith
  have i1 : IntervalIntegrable D' volume 0 1 := (hD'.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have i2 : IntervalIntegrable D volume 0 1 := (cD.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  rw [intervalIntegral.integral_sub i1 i2] at key
  linarith

/-! ## Symmetry -/

theorem IsPipeMode.conj_mode (h : IsPipeMode a m U V W) : IsPipeMode (-a) m (fun r => conj (U r)) (fun r => conj (V r)) fun r => conj (W r) := by
  have sc : ∀ {f : ℝ → ℂ}, ContDiff ℝ 1 f → ContDiff ℝ 1 fun r => conj (f r) := fun hf => conjCLE.contDiff.comp hf
  have zc : ∀ {f : ℝ → ℂ}, ZeroNearWalls f → ZeroNearWalls fun r => conj (f r) := fun ⟨ρ, h1, h2⟩ => ⟨ρ, h1, fun y hy => by simp [h2 y hy]⟩
  have dc : ∀ r, deriv (fun r => conj (V r)) r = conj (deriv V r) := fun r =>
    (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (h.smooth_V.differentiable (by simp) r).hasDerivAt).deriv
  refine ⟨sc h.smooth_U, sc h.smooth_V, sc h.smooth_W, zc h.zero_U, zc h.zero_V, zc h.zero_W, fun r => ?_, fun hm => by rw [h.axis_U hm, map_zero],
    fun h1 h2 => by rw [h.axis_V h1 h2, map_zero], fun h1 h2 => by rw [h.axis_W h1 h2, map_zero], fun h1 => by rw [← map_add, h.axis_one h1, map_zero]⟩
  have := congrArg conj (h.div r)
  rw [dc]
  simp only [map_mul, map_sub, map_neg, conj_ofReal, conj_I, map_intCast] at this
  rw [this]; push_cast; ring

theorem IsPipeMode.mirror_mode (h : IsPipeMode a m U V W) : IsPipeMode a (-m) U V fun r => -W r := by
  have h0 := h.div 0
  refine ⟨h.smooth_U, h.smooth_V, h.smooth_W.neg, h.zero_U, h.zero_V, (let ⟨ρ, h1, h2⟩ := h.zero_W; ⟨ρ, h1, fun y hy => by simp [h2 y hy]⟩), fun r => ?_, fun hm => h.axis_U fun e => hm (by rw [e]; rfl),
    fun h1 h2 => h.axis_V (fun e => h2 (by rw [e])) fun e => h1 (by rw [e]; rfl), fun h1 h2 => by rw [h.axis_W (fun e => h2 (by rw [e])) fun e => h1 (by rw [e]; rfl), neg_zero], fun h1 => ?_⟩
  · rw [h.div r]; push_cast; ring
  · have : m = -1 := by omega
    rw [this] at h0
    simp at h0
    linear_combination h0

/-- By symmetry nonnegative wave numbers are enough. -/
theorem modePos_abs (h : ModePos ν T Sx Sp |a| |m|) : ModePos ν T Sx Sp a m := by
  -- first the sign of `m`
  have step : ∀ a, ModePos ν T Sx Sp a |m| → ModePos ν T Sx Sp a m := fun a h => by
    rcases abs_choice m with e | e
    · rwa [e] at h
    · rw [e] at h
      intro U V W D hX hD hr
      refine h U V (fun r => -W r) D hX.mirror_mode hD fun r hr' => ?_
      rw [hr r hr']
      have d : deriv (fun r => -W r) r = -deriv W r := deriv.fun_neg
      have e1 : ‖((-m : ℤ) : ℂ) * V r + -W r‖ = ‖(m : ℂ) * V r + W r‖ := by rw [← norm_neg]; congr 1; push_cast; ring
      have e2 : ‖((-m : ℤ) : ℂ) * -W r + V r‖ = ‖(m : ℂ) * W r + V r‖ := by congr 1; push_cast; ring
      simp only [radForm, d, e1, e2, mul_neg, norm_neg]; push_cast; ring
  refine step a ?_
  rcases abs_choice a with e | e
  · rwa [e] at h
  · rw [e] at h
    intro U V W D hX hD hr
    refine h (fun r => conj (U r)) (fun r => conj (V r)) (fun r => conj (W r)) D hX.conj_mode hD fun r hr' => ?_
    rw [hr r hr']
    have dc : ∀ {f : ℝ → ℂ}, ContDiff ℝ 1 f → deriv (fun r => conj (f r)) r = conj (deriv f r) := fun hf =>
      (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (hf.differentiable (by simp) r).hasDerivAt).deriv
    have n1 : ∀ z : ℂ, ‖(r : ℂ) * conj z‖ = ‖(r : ℂ) * z‖ := fun z => by rw [norm_mul, norm_mul, RCLike.norm_conj]
    have n2 : ∀ z w : ℂ, ‖((|m| : ℤ) : ℂ) * conj z + conj w‖ = ‖((|m| : ℤ) : ℂ) * z + w‖ := fun z w => by
      rw [← RCLike.norm_conj (((|m| : ℤ) : ℂ) * z + w), map_add, map_mul, map_intCast]
    have n3 : (conj (U r) * conj (conj (V r))).re = (U r * conj (V r)).re := by rw [← map_mul, conj_re]
    simp only [radForm, dc hX.smooth_U, dc hX.smooth_V, dc hX.smooth_W, n1, n2, n3, RCLike.norm_conj, even_two, Even.neg_pow]

end ShearStability.Cert
