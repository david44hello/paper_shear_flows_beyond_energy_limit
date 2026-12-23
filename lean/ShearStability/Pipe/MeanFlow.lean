-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.FlowTerms

/-!
# The energy around a mean flow along the axis

For a mean flow `h (r²) e_x` the energy form around it is bounded from below: every mode with a wavevector different from zero is nonnegative, and the mean mode is a
problem for one function of the radius.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Filter Topology Pipe Fourier Cert Complex
open scoped ContDiff ComplexConjugate Interval

/-! ## Functions of the radius -/

/-- A Poincaré inequality on the disc for functions of the radius. -/
theorem poincare_disc {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (h1 : f 1 = 0) : 2 * ∫ r in (0 : ℝ)..1, r * f r ^ 2 ≤ ∫ r in (0 : ℝ)..1, r * deriv f r ^ 2 := by
  have cf := hf.continuous
  have cd := hf.continuous_deriv le_rfl
  have df : ∀ r, HasDerivAt f (deriv f r) r := fun r => (hf.differentiable (by simp) r).hasDerivAt
  have dF : ∀ r : ℝ, HasDerivAt (fun r => (r ^ 2 + r ^ 4) * f r ^ 2) ((2 * r + 4 * r ^ 3) * f r ^ 2 + (r ^ 2 + r ^ 4) * (2 * f r * deriv f r)) r := fun r =>
    (((hasDerivAt_pow 2 r).add (hasDerivAt_pow 4 r)).mul ((df r).pow 2)).congr_deriv (by simp)
  have c1 : Continuous fun r : ℝ => (2 * r + 4 * r ^ 3) * f r ^ 2 + (r ^ 2 + r ^ 4) * (2 * f r * deriv f r) := by fun_prop
  have h0 : ∫ r in (0 : ℝ)..1, ((2 * r + 4 * r ^ 3) * f r ^ 2 + (r ^ 2 + r ^ 4) * (2 * f r * deriv f r)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => dF r) (c1.intervalIntegrable _ _)]; simp [h1]
  have c2 : Continuous fun r : ℝ => r * deriv f r ^ 2 := by fun_prop
  have c3 : Continuous fun r : ℝ => 2 * (r * f r ^ 2) := by fun_prop
  have h2 : ∫ r in (0 : ℝ)..1, 2 * (r * f r ^ 2) ≤ ∫ r in (0 : ℝ)..1, (r * deriv f r ^ 2 + ((2 * r + 4 * r ^ 3) * f r ^ 2 + (r ^ 2 + r ^ 4) * (2 * f r * deriv f r))) := by
    refine intervalIntegral.integral_mono_on zero_le_one (c3.intervalIntegrable _ _) ((c2.add c1).intervalIntegrable _ _) fun r hr => ?_
    have h3 : 0 ≤ r * (deriv f r + (r + r ^ 3) * f r) ^ 2 := mul_nonneg hr.1 (sq_nonneg _)
    have h4 : 0 ≤ r ^ 3 * (4 - (1 + r ^ 2) ^ 2) * f r ^ 2 := by
      have : (1 + r ^ 2) ^ 2 ≤ 4 := by nlinarith [hr.1, hr.2, pow_le_one₀ hr.1 hr.2 (n := 2), sq_nonneg r]
      have h5 := pow_nonneg hr.1 3
      exact mul_nonneg (mul_nonneg h5 (by linarith)) (sq_nonneg _)
    linarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (c2.intervalIntegrable _ _) (c1.intervalIntegrable _ _), h0, add_zero] at h2
  exact h2

private theorem integral_five' {A B C D E : ℝ → ℝ} (a : Continuous A) (b : Continuous B) (c : Continuous C) (d : Continuous D) (e : Continuous E) :
    ∫ r in (0 : ℝ)..1, (A r - B r + C r - D r + E r) = (∫ r in (0 : ℝ)..1, A r) - (∫ r in (0 : ℝ)..1, B r) + (∫ r in (0 : ℝ)..1, C r) - (∫ r in (0 : ℝ)..1, D r) + ∫ r in (0 : ℝ)..1, E r := by
  have h1 : Continuous fun r => A r - B r := a.sub b
  have h2 : Continuous fun r => A r - B r + C r := h1.add c
  have h3 : Continuous fun r => A r - B r + C r - D r := h2.sub d
  rw [intervalIntegral.integral_add (h3.intervalIntegrable _ _) (e.intervalIntegrable _ _), intervalIntegral.integral_sub (h2.intervalIntegrable _ _) (d.intervalIntegrable _ _),
    intervalIntegral.integral_add (h1.intervalIntegrable _ _) (c.intervalIntegrable _ _), intervalIntegral.integral_sub (a.intervalIntegrable _ _) (b.intervalIntegrable _ _)]

/-- The functional of the mean flow is bounded from below by its value at a trial function `m₀`, up to the square of the residual `ρ`. -/
theorem mean_ge_disc {ν ℓ c₀ : ℝ} (hν : 0 ≤ ν) (hc₀ : 0 < c₀) (hc : c₀ + ℓ / 2 ≤ 2 * ν) {h h₁ h₂ m₀ m₁ m₂ ρ : ℝ → ℝ} (dh : ∀ r, HasDerivAt h (h₁ r) r)
    (dh₁ : ∀ r, HasDerivAt h₁ (h₂ r) r) (ch₂ : Continuous h₂) (dm : ∀ r, HasDerivAt m₀ (m₁ r) r) (dm₁ : ∀ r, HasDerivAt m₁ (m₂ r) r) (cm₂ : Continuous m₂)
    (hm1 : m₀ 1 = 0) (cρ : Continuous ρ) (hρ : ∀ r, r * ρ r = 2 * ν * (r * m₂ r + m₁ r) + ν * (r * h₂ r + h₁ r) + ℓ * r * (m₀ r + h r))
    {m : ℝ → ℝ} (hm : ContDiff ℝ 1 m) (hz : m 1 = 0) :
    (∫ r in (0 : ℝ)..1, r * (ν * m₁ r ^ 2 + ν * h₁ r * m₁ r - ℓ / 2 * (m₀ r + h r) ^ 2)) - (∫ r in (0 : ℝ)..1, r * ρ r ^ 2) / (4 * c₀) ≤
      ∫ r in (0 : ℝ)..1, r * (ν * deriv m r ^ 2 + ν * h₁ r * deriv m r - ℓ / 2 * (m r + h r) ^ 2) := by
  have ch : Continuous h := continuous_iff_continuousAt.2 fun r => (dh r).continuousAt
  have ch₁ : Continuous h₁ := continuous_iff_continuousAt.2 fun r => (dh₁ r).continuousAt
  have cm₀ : Continuous m₀ := continuous_iff_continuousAt.2 fun r => (dm r).continuousAt
  have cm₁ : Continuous m₁ := continuous_iff_continuousAt.2 fun r => (dm₁ r).continuousAt
  have cm := hm.continuous
  have cm' := hm.continuous_deriv le_rfl
  have dm' : ∀ r, HasDerivAt m (deriv m r) r := fun r => (hm.differentiable (by simp) r).hasDerivAt
  -- the difference
  have de : ∀ r, HasDerivAt (fun r => m r - m₀ r) (deriv m r - m₁ r) r := fun r => (dm' r).sub (dm r)
  have he : ContDiff ℝ 1 fun r => m r - m₀ r := by
    refine hm.sub (contDiff_one_iff_deriv.2 ⟨fun r => (dm r).differentiableAt, ?_⟩)
    rw [show deriv m₀ = m₁ from funext fun r => (dm r).deriv]; exact cm₁
  have p := poincare_disc he (by simp [hz, hm1])
  simp only [(de _).deriv] at p
  have dG : ∀ r, HasDerivAt (fun r => (2 * ν * (r * m₁ r) + ν * (r * h₁ r)) * (m r - m₀ r))
      ((2 * ν * (m₁ r + r * m₂ r) + ν * (h₁ r + r * h₂ r)) * (m r - m₀ r) + (2 * ν * (r * m₁ r) + ν * (r * h₁ r)) * (deriv m r - m₁ r)) r := fun r =>
    ((((((hasDerivAt_id r).mul (dm₁ r)).const_mul (2 * ν)).add (((hasDerivAt_id r).mul (dh₁ r)).const_mul ν))).mul (de r)).congr_deriv (by simp)
  have cG : Continuous fun r => (2 * ν * (m₁ r + r * m₂ r) + ν * (h₁ r + r * h₂ r)) * (m r - m₀ r) + (2 * ν * (r * m₁ r) + ν * (r * h₁ r)) * (deriv m r - m₁ r) := by fun_prop
  have hG : ∫ r in (0 : ℝ)..1, ((2 * ν * (m₁ r + r * m₂ r) + ν * (h₁ r + r * h₂ r)) * (m r - m₀ r) + (2 * ν * (r * m₁ r) + ν * (r * h₁ r)) * (deriv m r - m₁ r)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => dG r) (cG.intervalIntegrable _ _)]; simp [hz, hm1]
  have c1 : Continuous fun r => r * (ν * m₁ r ^ 2 + ν * h₁ r * m₁ r - ℓ / 2 * (m₀ r + h r) ^ 2) := by fun_prop
  have c2 : Continuous fun r => r * ρ r ^ 2 := by fun_prop
  have c3 : Continuous fun r => r * (ν * deriv m r ^ 2 + ν * h₁ r * deriv m r - ℓ / 2 * (m r + h r) ^ 2) := by fun_prop
  have c4 : Continuous fun r => r * (deriv m r - m₁ r) ^ 2 := by fun_prop
  have c5 : Continuous fun r => r * (m r - m₀ r) ^ 2 := by fun_prop
  have hin : ∫ r in (0 : ℝ)..1, (r * (ν * m₁ r ^ 2 + ν * h₁ r * m₁ r - ℓ / 2 * (m₀ r + h r) ^ 2) - 1 / (4 * c₀) * (r * ρ r ^ 2) +
      ν * (r * (deriv m r - m₁ r) ^ 2) - (c₀ + ℓ / 2) * (r * (m r - m₀ r) ^ 2) +
      ((2 * ν * (m₁ r + r * m₂ r) + ν * (h₁ r + r * h₂ r)) * (m r - m₀ r) + (2 * ν * (r * m₁ r) + ν * (r * h₁ r)) * (deriv m r - m₁ r))) ≤
      ∫ r in (0 : ℝ)..1, r * (ν * deriv m r ^ 2 + ν * h₁ r * deriv m r - ℓ / 2 * (m r + h r) ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one ((((((c1.sub (continuous_const.mul c2)).add (continuous_const.mul c4)).sub (continuous_const.mul c5)).add cG)).intervalIntegrable _ _)
      (c3.intervalIntegrable _ _) fun r hr => ?_
    have s : 0 ≤ r * (c₀ * ((m r - m₀ r) - ρ r / (2 * c₀)) ^ 2) := mul_nonneg hr.1 (mul_nonneg hc₀.le (sq_nonneg _))
    have e : r * (c₀ * ((m r - m₀ r) - ρ r / (2 * c₀)) ^ 2) = c₀ * (r * (m r - m₀ r) ^ 2) - (r * ρ r) * (m r - m₀ r) + 1 / (4 * c₀) * (r * ρ r ^ 2) := by field_simp; ring
    rw [e, hρ] at s
    refine sub_nonneg.1 (s.trans (le_of_eq ?_))
    ring
  have d2 : Continuous fun r => 1 / (4 * c₀) * (r * ρ r ^ 2) := continuous_const.mul c2
  have d4 : Continuous fun r => ν * (r * (deriv m r - m₁ r) ^ 2) := continuous_const.mul c4
  have d5 : Continuous fun r => (c₀ + ℓ / 2) * (r * (m r - m₀ r) ^ 2) := continuous_const.mul c5
  rw [integral_five' c1 d2 d4 d5 cG, hG, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hin
  have p0 : 0 ≤ ∫ r in (0 : ℝ)..1, r * (m r - m₀ r) ^ 2 := intervalIntegral.integral_nonneg zero_le_one fun r hr => mul_nonneg hr.1 (sq_nonneg _)
  have p1 := mul_le_mul_of_nonneg_left p hν
  have p2 := mul_le_mul_of_nonneg_right hc p0
  have e1 : 1 / (4 * c₀) * ∫ r in (0 : ℝ)..1, r * ρ r ^ 2 = (∫ r in (0 : ℝ)..1, r * ρ r ^ 2) / (4 * c₀) := by ring
  rw [e1] at hin
  linarith

/-! ## The mean mode of a test field -/

variable {L : ℝ} {u : Point → Vec}

/-- The mean value of a function with a weight in the radius is an integral of its mean coefficient. -/
theorem tm_weight {w : ℝ → ℝ} (hw : Continuous w) {f : Point → ℝ} (hf : IsBoxField L (2 * Real.pi) fun p => ((f p : ℝ) : ℂ)) :
    tm L (fun p => w p.2.1 * f p) = ∫ r in (0 : ℝ)..1, r * (w r * (co L f 0 r).re) := by
  have cf : Continuous f := continuous_re.comp hf.smooth.continuous
  have cw : Continuous fun y : ℝ => max y 0 * w y := (continuous_id.max continuous_const).mul hw
  have h := congrArg Complex.re (meanBox_weight (P₁ := L) (P₂ := 2 * Real.pi) cw cf)
  rw [ofReal_re] at h
  have e : tm L (fun p => w p.2.1 * f p) = meanBox L (2 * Real.pi) fun p => max p.2.1 0 * w p.2.1 * f p := by rw [tm]; congr 1; funext p; ring
  have cc : Continuous fun y => ((max y 0 * w y : ℝ) : ℂ) * co L f 0 y := (continuous_ofReal.comp cw).mul (continuous_co hf 0)
  have cr : Continuous fun y => w y * (co L f 0 y).re := hw.mul (continuous_re.comp (continuous_co hf 0))
  rw [e, h, ← integral_max cr]
  change (∫ y in (-1 : ℝ)..1, ((max y 0 * w y : ℝ) : ℂ) * co L f 0 y).re = _
  rw [← integral_re_eq cc]
  exact intervalIntegral.integral_congr fun y _ => by rw [re_ofReal_mul]; ring

theorem co_zero_real (f : Point → ℝ) (r : ℝ) : conj (co L f 0 r) = co L f 0 r := by
  have := coeff_neg (P₁ := L) (P₂ := 2 * Real.pi) (f := fun p => ((f p : ℝ) : ℂ)) (fun p => conj_ofReal _) 0 r
  rw [neg_zero] at this
  exact this.symm

/-- The radial component has no mean value. -/
theorem co_radial_zero (hL : 0 < L) (hu : IsTestField (.pipe L) u) (r : ℝ) : co L (cu u 1) 0 r = 0 := by
  have h := isPipeMode hL hu 0
  have hd : ∀ r, HasDerivAt (fun r : ℝ => (r : ℂ) * mV L u 0 r) 0 r := fun r =>
    ((ofRealCLM.hasDerivAt (x := r)).mul ((h.smooth_V.differentiable (by simp) r).hasDerivAt)).congr_deriv (by
      have := h.div r
      simp at this ⊢; rw [this]; ring)
  have hc : ∀ r : ℝ, (r : ℂ) * mV L u 0 r = 0 := fun r => by
    have := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) r 0
    rw [this]; simp
  change mV L u 0 r = 0
  rcases eq_or_ne r 0 with rfl | hr
  · exact h.axis_V (by simp) (by simp)
  · exact (mul_eq_zero.1 (hc r)).resolve_left (by exact_mod_cast hr)

theorem tm_radial (hL : 0 < L) (hu : IsTestField (.pipe L) u) {w : ℝ → ℝ} (hw : Continuous w) : tm L (fun p => w p.2.1 * cu u 1 p) = 0 := by
  rw [tm_weight hw (isBoxField_cu hu 1)]; simp [co_radial_zero hL hu]

theorem tm_stream (hL : 0 < L) (hu : IsTestField (.pipe L) u) {w : ℝ → ℝ} (hw : Continuous w) (i : Fin 3) : tm L (fun p => w p.2.1 * cg u 0 i p) = 0 := by
  have e : ∀ r, co L (cg u 0 i) 0 r = 0 := fun r => by rw [(co_cg hL hu 0 i r).1]; simp
  rw [tm_weight hw (isBoxField_cg hu 0 i)]; simp [e]

/-- **The energy form around the mean flow `h`, for a test field of the pipe.** -/
theorem shift_field_ge (hL : 0 < L) (hu : IsTestField (.pipe L) u) {ν ℓ C₁ : ℝ} {h h₁ : ℝ → ℝ} (hν : 0 ≤ ν) (hrate : ℓ / 2 ≤ ν)
    (dh : ∀ r, HasDerivAt h (h₁ r) r) (ch₁ : Continuous h₁)
    (single : ∀ n : ℤ × ℤ, n ≠ 0 → ModePos ν (fun r => -2 * r - h₁ r) (fun _ => ℓ / 2) (fun _ => ℓ / 2) (2 * Real.pi * n.1 / L) n.2)
    (mean : ∀ m : ℝ → ℝ, ContDiff ℝ 1 m → m 1 = 0 → -C₁ ≤ ∫ r in (0 : ℝ)..1, r * (ν * deriv m r ^ 2 + ν * h₁ r * deriv m r - ℓ / 2 * (m r + h r) ^ 2)) :
    -C₁ ≤ (tm L fun p => ν * ∑ j, ∑ i, cg u j i p ^ 2 + ((-2 * p.2.1 - h₁ p.2.1) * (cu u 0 p * cu u 1 p) - ℓ / 2 * cu u 0 p ^ 2 - ℓ / 2 * (cu u 1 p ^ 2 + cu u 2 p ^ 2))) +
      ν * (tm L fun p => h₁ p.2.1 * cg u 1 0 p) - ℓ / 2 * (2 * (tm L fun p => h p.2.1 * cu u 0 p) + ∫ r in (0 : ℝ)..1, r * h r ^ 2) := by
  have ch : Continuous h := continuous_iff_continuousAt.2 fun r => (dh r).continuousAt
  have cT : Continuous fun r => -2 * r - h₁ r := (continuous_const.mul continuous_id).sub ch₁
  have hs := hasSum_modes (ν := ν) hL hu cT (continuous_const (y := ℓ / 2)) (continuous_const (y := ℓ / 2))
  have h0 : ∫ r in (0 : ℝ)..1, modeDens L ν (fun r => -2 * r - h₁ r) (fun _ => ℓ / 2) (fun _ => ℓ / 2) u 0 r ≤ _ := le_hasSum hs 0 fun n hn =>
    single n hn _ _ _ _ (isPipeMode hL hu n) (continuous_modeDens hu cT continuous_const continuous_const n).continuousOn fun r _ => radForm_modeDens hL hu n r
  -- the mean mode
  set m : ℝ → ℝ := fun r => (co L (cu u 0) 0 r).re with hm
  have cd := contDiff_co (isBoxField_cu hu 0) 0
  have sm : ContDiff ℝ 1 m := reCLM.contDiff.comp cd
  have dm : ∀ r, deriv m r = (co L (cg u 1 0) 0 r).re := fun r => by
    have h1 : HasDerivAt (co L (cu u 0) 0) (co L (cg u 1 0) 0 r) r := by
      rw [← (co_cg hL hu 0 0 r).2.1]; exact (cd.differentiable (by simp) r).hasDerivAt
    exact (hasDerivAt_re h1).deriv
  have m1 : m 1 = 0 := by
    obtain ⟨ρ, h1, h2⟩ := zero_co (isBoxField_cu hu 0) 0
    simp only [hm]; rw [h2 1 (by simpa using h1.le)]; simp
  have hmean := mean m sm m1
  have cm := sm.continuous
  have cm' := sm.continuous_deriv le_rfl
  have real_sq : ∀ z : ℂ, conj z = z → ‖z‖ ^ 2 = z.re ^ 2 := fun z hz => by
    have : z.im = 0 := conj_eq_iff_im.1 hz
    rw [← normSq_eq_norm_sq, normSq_apply, this]; ring
  have low : ∫ r in (0 : ℝ)..1, r * (ν * deriv m r ^ 2 - ℓ / 2 * m r ^ 2) ≤ ∫ r in (0 : ℝ)..1, modeDens L ν (fun r => -2 * r - h₁ r) (fun _ => ℓ / 2) (fun _ => ℓ / 2) u 0 r := by
    have c1 : Continuous fun r => r * (ν * deriv m r ^ 2 - ℓ / 2 * m r ^ 2) := by fun_prop
    refine intervalIntegral.integral_mono_on zero_le_one (c1.intervalIntegrable _ _)
      ((continuous_modeDens hu cT continuous_const continuous_const 0).intervalIntegrable _ _) fun r hr => ?_
    refine mul_le_mul_of_nonneg_left ?_ hr.1
    rw [co_radial_zero hL hu, map_zero, mul_zero, zero_re, norm_zero, mul_zero, dm]
    have e1 := real_sq _ (co_zero_real (L := L) (cg u 1 0) r)
    have e2 := real_sq _ (co_zero_real (L := L) (cu u 0) r)
    have e3 : ‖co L (cu u 2) 0 r‖ ^ 2 ≤ ‖co L (cg u 2 1) 0 r‖ ^ 2 := by
      have k := (co_cg hL hu 0 1 r).2.2
      have k' : (r : ℂ) * co L (cg u 2 1) 0 r + co L (cu u 2) 0 r = I * ((0 : ℤ) : ℂ) * co L (cu u 1) 0 r := k
      have k2 : co L (cu u 2) 0 r = -((r : ℂ) * co L (cg u 2 1) 0 r) := by
        rw [Int.cast_zero, mul_zero, zero_mul] at k'; exact eq_neg_of_add_eq_zero_right k'
      rw [k2, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hr.1, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr.1 hr.2)
    have e4 : ‖co L (cg u 1 0) 0 r‖ ^ 2 + ‖co L (cg u 2 1) 0 r‖ ^ 2 ≤ ∑ j, ∑ i, ‖co L (cg u j i) 0 r‖ ^ 2 := by
      simp only [Fin.sum_univ_three]
      have := fun j i => sq_nonneg ‖co L (cg u j i) 0 r‖
      linarith [this 0 0, this 0 1, this 0 2, this 1 1, this 1 2, this 2 0, this 2 2]
    have e5 := mul_le_mul_of_nonneg_left e4 hν
    have e6 := mul_le_mul_of_nonneg_left e3 hν
    have e7 := mul_le_mul_of_nonneg_right hrate (sq_nonneg ‖co L (cu u 2) 0 r‖)
    have e8 : m r ^ 2 = ‖co L (cu u 0) 0 r‖ ^ 2 := e2.symm
    rw [e8, ← e1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    linarith
  have t1 : (tm L fun p => h₁ p.2.1 * cg u 1 0 p) = ∫ r in (0 : ℝ)..1, r * (h₁ r * deriv m r) := by
    rw [tm_weight ch₁ (isBoxField_cg hu 1 0)]; simp only [dm]
  have t2 : (tm L fun p => h p.2.1 * cu u 0 p) = ∫ r in (0 : ℝ)..1, r * (h r * m r) := tm_weight ch (isBoxField_cu hu 0)
  have split : ∫ r in (0 : ℝ)..1, r * (ν * deriv m r ^ 2 + ν * h₁ r * deriv m r - ℓ / 2 * (m r + h r) ^ 2) =
      (∫ r in (0 : ℝ)..1, r * (ν * deriv m r ^ 2 - ℓ / 2 * m r ^ 2)) + ν * (∫ r in (0 : ℝ)..1, r * (h₁ r * deriv m r)) -
        ℓ / 2 * (2 * (∫ r in (0 : ℝ)..1, r * (h r * m r)) + ∫ r in (0 : ℝ)..1, r * h r ^ 2) := by
    have c1 : Continuous fun r => r * (ν * deriv m r ^ 2 - ℓ / 2 * m r ^ 2) := by fun_prop
    have c2 : Continuous fun r => ν * (r * (h₁ r * deriv m r)) := by fun_prop
    have c3 : Continuous fun r => ℓ / 2 * (2 * (r * (h r * m r)) + r * h r ^ 2) := by fun_prop
    have c4 : Continuous fun r => 2 * (r * (h r * m r)) := by fun_prop
    have c5 : Continuous fun r => r * h r ^ 2 := by fun_prop
    have c0 : Continuous fun _ : ℝ => (0 : ℝ) := continuous_const
    have q := integral_five' c1 c0 c2 c3 c0
    have k := integral_five' c5 c0 c4 c0 c0
    simp only [sub_zero, add_zero, intervalIntegral.integral_const_mul, intervalIntegral.integral_zero] at q k
    have k' : ∫ r in (0 : ℝ)..1, (2 * (r * (h r * m r)) + r * h r ^ 2) = 2 * (∫ r in (0 : ℝ)..1, r * (h r * m r)) + ∫ r in (0 : ℝ)..1, r * h r ^ 2 := by
      rw [add_comm (2 * _), ← k]; exact intervalIntegral.integral_congr fun r _ => by ring
    rw [k'] at q
    rw [← q]
    exact intervalIntegral.integral_congr fun r _ => by ring
  rw [t1, t2]
  rw [split] at hmean
  have h0' : ∫ r in (0 : ℝ)..1, modeDens L ν (fun r => -2 * r - h₁ r) (fun _ => ℓ / 2) (fun _ => ℓ / 2) u 0 r ≤
    tm L fun p => ν * ∑ j, ∑ i, cg u j i p ^ 2 + ((-2 * p.2.1 - h₁ p.2.1) * (cu u 0 p * cu u 1 p) - ℓ / 2 * cu u 0 p ^ 2 - ℓ / 2 * (cu u 1 p ^ 2 + cu u 2 p ^ 2)) := h0
  linarith

end ShearStability.Tube
