-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.RollPhase

/-!
# The energy form around a mean flow, for a test field

`ShiftCert` lists the inequalities for single modes and for the mean flow. `ShiftCert.field_ge` adds them up. `mean_ge` gives the inequality for the mean flow from a trial
function that solves the equation of the minimum up to a small residual.
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval ComplexConjugate ContDiff

namespace ShearStability.Cert

open Fourier

/-! ## The mean flow -/

private theorem ii {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume (-1) 1 := hf.intervalIntegrable _ _

/-- A Poincaré inequality for real functions that vanish at the walls. -/
theorem poincare_real {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (h0 : f (-1) = 0) (h1 : f 1 = 0) : 9 / 4 * ∫ y in (-1 : ℝ)..1, f y ^ 2 ≤ ∫ y in (-1 : ℝ)..1, deriv f y ^ 2 := by
  have hc : ContDiff ℝ 1 fun y => (f y : ℂ) := Complex.ofRealCLM.contDiff.comp hf
  have h := ShearStability.Couette.wirtinger (l := -1) (r := 1) (θ := 3 / 2) (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three]) hc (by simp [h0]) (by simp [h1])
  have e : ∀ y, deriv (fun y => (f y : ℂ)) y = ((deriv f y : ℝ) : ℂ) := fun y => (hf.differentiable one_ne_zero y).hasDerivAt.ofReal_comp.deriv
  simp only [e, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  norm_num at h
  exact h

/-- The functional of the mean flow is bounded from below by its value at a trial function `m₀`, up to the square of the residual. -/
theorem mean_ge {ν ℓ c₀ : ℝ} (hν : 0 ≤ ν) (hc₀ : 0 < c₀) (hc : c₀ + ℓ / 2 ≤ 9 / 4 * ν) {h h₁ h₂ m₀ m₁ m₂ : ℝ → ℝ} (dh : ∀ y, HasDerivAt h (h₁ y) y)
    (dh₁ : ∀ y, HasDerivAt h₁ (h₂ y) y) (ch₂ : Continuous h₂) (dm : ∀ y, HasDerivAt m₀ (m₁ y) y) (dm₁ : ∀ y, HasDerivAt m₁ (m₂ y) y) (cm₂ : Continuous m₂)
    (hm0 : m₀ (-1) = 0) (hm1 : m₀ 1 = 0) {m : ℝ → ℝ} (hm : ContDiff ℝ 1 m) (hz : ZeroNearWalls m) :
    (∫ y in (-1 : ℝ)..1, (ν * m₁ y ^ 2 + ν * h₁ y * m₁ y - ℓ / 2 * (m₀ y + h y) ^ 2)) -
        (∫ y in (-1 : ℝ)..1, (2 * ν * m₂ y + ν * h₂ y + ℓ * (m₀ y + h y)) ^ 2) / (4 * c₀) ≤
      ∫ y in (-1 : ℝ)..1, (ν * deriv m y ^ 2 + ν * h₁ y * deriv m y - ℓ / 2 * (m y + h y) ^ 2) := by
  have ch : Continuous h := continuous_iff_continuousAt.2 fun y => (dh y).continuousAt
  have ch₁ : Continuous h₁ := continuous_iff_continuousAt.2 fun y => (dh₁ y).continuousAt
  have cm₀ : Continuous m₀ := continuous_iff_continuousAt.2 fun y => (dm y).continuousAt
  have cm₁ : Continuous m₁ := continuous_iff_continuousAt.2 fun y => (dm₁ y).continuousAt
  have cm := hm.continuous
  have cm' := hm.continuous_deriv le_rfl
  have em : deriv m₀ = m₁ := funext fun y => (dm y).deriv
  have sm₀ : ContDiff ℝ 1 m₀ := contDiff_one_iff_deriv.2 ⟨fun y => (dm y).differentiableAt, by rw [em]; exact cm₁⟩
  let k : ℝ → ℝ := fun y => m y - m₀ y
  have sk : ContDiff ℝ 1 k := hm.sub sm₀
  have dk : ∀ y, deriv k y = deriv m y - m₁ y := fun y => ((hm.differentiable one_ne_zero y).hasDerivAt.sub (dm y)).deriv
  have ck := sk.continuous
  have ck' := sk.continuous_deriv le_rfl
  have k0 : k (-1) = 0 := by simp only [k, hm0, hz.at_wall.2, sub_zero]
  have k1 : k 1 = 0 := by simp only [k, hm1, hz.at_wall.1, sub_zero]
  have hP := poincare_real sk k0 k1
  -- the linear term by parts
  let F : ℝ → ℝ := fun y => (2 * ν * m₁ y + ν * h₁ y) * k y
  have hF : ∀ y, HasDerivAt F ((2 * ν * m₂ y + ν * h₂ y) * k y + (2 * ν * m₁ y + ν * h₁ y) * deriv k y) y := fun y =>
    (((dm₁ y).const_mul (2 * ν)).add ((dh₁ y).const_mul ν)).mul (sk.differentiable one_ne_zero y).hasDerivAt
  have hparts := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1) (fun y _ => hF y) (ii (by fun_prop))
  have hF0 : F 1 - F (-1) = 0 := by simp only [F, k0, k1]; ring
  rw [hF0] at hparts
  have hsq : 0 ≤ ∫ y in (-1 : ℝ)..1, k y ^ 2 := intervalIntegral.integral_nonneg (by norm_num) fun y _ => sq_nonneg _
  have hQ : c₀ * ∫ y in (-1 : ℝ)..1, k y ^ 2 ≤ ν * (∫ y in (-1 : ℝ)..1, deriv k y ^ 2) - ℓ / 2 * ∫ y in (-1 : ℝ)..1, k y ^ 2 := by
    have := mul_le_mul_of_nonneg_left hP hν
    have := mul_le_mul_of_nonneg_right hc hsq
    linarith
  have hR : 0 ≤ ∫ y in (-1 : ℝ)..1, (c₀ * k y ^ 2 - (2 * ν * m₂ y + ν * h₂ y + ℓ * (m₀ y + h y)) * k y +
      1 / (4 * c₀) * (2 * ν * m₂ y + ν * h₂ y + ℓ * (m₀ y + h y)) ^ 2) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun y _ => ?_
    have : c₀ * k y ^ 2 - (2 * ν * m₂ y + ν * h₂ y + ℓ * (m₀ y + h y)) * k y + 1 / (4 * c₀) * (2 * ν * m₂ y + ν * h₂ y + ℓ * (m₀ y + h y)) ^ 2 =
        (2 * c₀ * k y - (2 * ν * m₂ y + ν * h₂ y + ℓ * (m₀ y + h y))) ^ 2 / (4 * c₀) := by field_simp; ring
    rw [this]
    positivity
  rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)), intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hR
  have e : ∫ y in (-1 : ℝ)..1, (ν * deriv m y ^ 2 + ν * h₁ y * deriv m y - ℓ / 2 * (m y + h y) ^ 2) =
      (∫ y in (-1 : ℝ)..1, (ν * m₁ y ^ 2 + ν * h₁ y * m₁ y - ℓ / 2 * (m₀ y + h y) ^ 2)) + (ν * (∫ y in (-1 : ℝ)..1, deriv k y ^ 2) - ℓ / 2 * ∫ y in (-1 : ℝ)..1, k y ^ 2) +
        ((∫ y in (-1 : ℝ)..1, ((2 * ν * m₂ y + ν * h₂ y) * k y + (2 * ν * m₁ y + ν * h₁ y) * deriv k y)) -
          ∫ y in (-1 : ℝ)..1, (2 * ν * m₂ y + ν * h₂ y + ℓ * (m₀ y + h y)) * k y) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)),
      ← intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)), ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
      ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop))]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [dk, k]
    ring
  rw [e, hparts]
  rw [one_div_mul_eq_div] at hR
  linarith

/-! ## Mean values with a weight in the height -/

variable {P₁ P₂ : ℝ} {u : Point → Vec}

theorem coeff_zero_eq (g : Point → ℂ) (y : ℝ) : coeff P₁ P₂ g (0, 0) y = (((P₁ * P₂)⁻¹ : ℝ) : ℂ) * ∫ h in Ioc 0 P₁ ×ˢ Ioc 0 P₂, g (h.1, y, h.2) := by
  rw [coeff, Periods.boxCoeff, Complex.real_smul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  simp

/-- The mean value of a function with a weight in `y` is an integral of its mean coefficient. -/
theorem meanBox_weight {w : ℝ → ℝ} (hw : Continuous w) {g : Point → ℝ} (hg : Continuous g) :
    ((meanBox P₁ P₂ fun p => w p.2.1 * g p : ℝ) : ℂ) = ∫ y in (-1 : ℝ)..1, (w y : ℂ) * coeff P₁ P₂ (fun p => (g p : ℂ)) (0, 0) y := by
  have hy : Continuous fun p : Point => p.2.1 := by fun_prop
  have hΦ : Continuous fun p : Point => (w p.2.1 : ℂ) * (g p : ℂ) := (Complex.continuous_ofReal.comp (hw.comp hy)).mul (Complex.continuous_ofReal.comp hg)
  have e1 : ((∫ p in (Domain.channel P₁ P₂).cell, w p.2.1 * g p : ℝ) : ℂ) = ∫ p in (Domain.channel P₁ P₂).cell, (w p.2.1 : ℂ) * (g p : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rw [meanBox, Complex.ofReal_mul, e1, integral_cell hΦ, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [coeff_zero_eq, integral_const_mul]
  ring

theorem meanBox_height (h₁ : 0 < P₁) (h₂ : 0 < P₂) {w : ℝ → ℝ} (hw : Continuous w) : (meanBox P₁ P₂ fun p => w p.2.1) = ∫ y in (-1 : ℝ)..1, w y := by
  have h := meanBox_weight (P₁ := P₁) (P₂ := P₂) hw (g := fun _ => 1) continuous_const
  have e : ∀ y, coeff P₁ P₂ (fun _ => ((1 : ℝ) : ℂ)) (0, 0) y = 1 := fun y => by
    rw [coeff_zero_eq]
    have hP : ((P₁ * P₂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos h₁ h₂).ne'
    have hv : (volume : Measure (ℝ × ℝ)).real (Ioc 0 P₁ ×ˢ Ioc 0 P₂) = P₁ * P₂ := by
      rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal (by linarith), sub_zero, sub_zero]
    simp only [Complex.ofReal_one, integral_const, measureReal_restrict_apply_univ, hv, Complex.real_smul, mul_one]
    rw [Complex.ofReal_inv, inv_mul_cancel₀ hP]
  simp only [e, mul_one, intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

/-! ## The sum over the modes -/

/-- What the kernel checks prove for the shift `h` of one box. -/
structure ShiftCert (a₀ β ν ℓ C₁ : ℝ) (h h₁ : ℝ → ℝ) : Prop where
  nonneg_ν : 0 ≤ ν
  rate : ℓ / 2 ≤ 9 / 4 * ν
  der : ∀ y, HasDerivAt h (h₁ y) y
  cont : Continuous h₁
  single : ∀ n : ℤ × ℤ, n ≠ 0 → ∀ u v o, IsMode (a₀ * n.1) (β * n.2) u v o →
    0 ≤ ∫ y in (-1 : ℝ)..1, dens ν (ℓ / 2) (fun y => 1 - h₁ y) (fun _ => 0) (a₀ * n.1) (β * n.2) u v o y
  mean : ∀ m : ℝ → ℝ, ContDiff ℝ 1 m → ZeroNearWalls m →
    -C₁ ≤ ∫ y in (-1 : ℝ)..1, (ν * deriv m y ^ 2 + ν * h₁ y * deriv m y - ℓ / 2 * (m y + h y) ^ 2)

/-- **The energy form around the mean flow `h`, for a test field.** -/
theorem ShiftCert.field_ge (h₁' : 0 < P₁) (h₂' : 0 < P₂) {ν ℓ C₁ : ℝ} {h h₁ : ℝ → ℝ} (C : ShiftCert (2 * Real.pi / P₁) (2 * Real.pi / P₂) ν ℓ C₁ h h₁)
    (hu : IsTestField (.channel P₁ P₂) u) :
    -C₁ ≤ (meanBox P₁ P₂ fun p => ν * ‖gradient u p‖ ^ 2 + (1 - h₁ p.2.1) * (u p 0 * u p 1) - ℓ / 2 * ‖u p‖ ^ 2) +
      ν * (meanBox P₁ P₂ fun p => h₁ p.2.1 * gradient u p (1, 0)) - ℓ / 2 * (2 * (meanBox P₁ P₂ fun p => h p.2.1 * u p 0) + ∫ y in (-1 : ℝ)..1, h y ^ 2) := by
  have ch : Continuous h := continuous_iff_continuousAt.2 fun y => (C.der y).continuousAt
  have ch₁ := C.cont
  have cW : Continuous fun y => 1 - h₁ y := continuous_const.sub ch₁
  have X := modeFamily h₁' h₂' hu
  have S := hasSum_energy h₁' h₂' hu ν (ℓ / 2) cW (s := fun _ => 0) continuous_const
  have h0 := le_hasSum S (0, 0) fun n hn => C.single n hn _ _ _ (X.mode n)
  have e0 : (fun p : Point => ν * ‖gradient u p‖ ^ 2 + (1 - h₁ p.2.1) * (u p 0 * u p 1) - ℓ / 2 * ‖u p‖ ^ 2 - 0 * (u p 1 ^ 2 + u p 2 ^ 2)) =
      fun p => ν * ‖gradient u p‖ ^ 2 + (1 - h₁ p.2.1) * (u p 0 * u p 1) - ℓ / 2 * ‖u p‖ ^ 2 := funext fun p => by ring
  rw [e0] at h0
  -- the mode without waves
  have m0' := X.mode (0, 0)
  have m0 : IsMode 0 0 (coefU P₁ P₂ u (0, 0)) (coefV P₁ P₂ u (0, 0)) (coefO P₁ P₂ u (0, 0)) := by simpa using m0'
  have hv0 := m0.normal_eq_zero
  have hu0 : ∀ y, (coefU P₁ P₂ u (0, 0) y).im = 0 := fun y => by
    have := congrArg Complex.im (X.real_u (0, 0) y)
    simp only [Prod.neg_mk, neg_zero, Complex.conj_im] at this
    linarith
  have hudi : ∀ y, (deriv (coefU P₁ P₂ u (0, 0)) y).im = 0 := fun y => by
    rw [← deriv_im m0.smooth_u, show (fun y => (coefU P₁ P₂ u (0, 0) y).im) = fun _ => 0 from funext hu0, deriv_const]
  let m : ℝ → ℝ := fun y => (coefU P₁ P₂ u (0, 0) y).re
  have sm : ContDiff ℝ 1 m := contDiff_re m0.smooth_u
  have dm : ∀ y, deriv m y = (deriv (coefU P₁ P₂ u (0, 0)) y).re := fun y => deriv_re m0.smooth_u y
  have key := C.mean m sm m0.zero_u.re
  have cm := sm.continuous
  have cm' := sm.continuous_deriv le_rfl
  have co := m0.smooth_o.continuous
  have co' := m0.smooth_o.continuous_deriv le_rfl
  have hP := poincare m0.smooth_o m0.zero_o
  have hOo : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖coefO P₁ P₂ u (0, 0) y‖ ^ 2 := intervalIntegral.integral_nonneg (by norm_num) fun y _ => by positivity
  have e1 : modeEnergy ν (ℓ / 2) (fun y => 1 - h₁ y) (fun _ => 0) (2 * Real.pi / P₁) (2 * Real.pi / P₂) (coefU P₁ P₂ u) (coefV P₁ P₂ u) (coefO P₁ P₂ u) (0, 0) =
      (∫ y in (-1 : ℝ)..1, (ν * deriv m y ^ 2 - ℓ / 2 * m y ^ 2)) + (ν * (∫ y in (-1 : ℝ)..1, ‖deriv (coefO P₁ P₂ u (0, 0)) y‖ ^ 2) -
        ℓ / 2 * ∫ y in (-1 : ℝ)..1, ‖coefO P₁ P₂ u (0, 0) y‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)),
      ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop))]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have d1 : deriv (coefV P₁ P₂ u (0, 0)) y = 0 := by rw [m0.div]; simp
    simp only [dens, hv0, d1, dm]
    rw [norm_sq_eq (coefU P₁ P₂ u (0, 0) y), norm_sq_eq (deriv (coefU P₁ P₂ u (0, 0)) y), hu0, hudi]
    simp
    ring
  -- the linear terms
  have l1 : (meanBox P₁ P₂ fun p => h p.2.1 * u p 0) = ∫ y in (-1 : ℝ)..1, h y * m y := by
    have a := congrArg Complex.re (meanBox_weight (P₁ := P₁) (P₂ := P₂) ch (continuous_cpt hu 0))
    rw [Complex.ofReal_re] at a
    have cc : Continuous fun y => (h y : ℂ) * coeff P₁ P₂ (fun p => ((u p 0 : ℝ) : ℂ)) (0, 0) y := (Complex.continuous_ofReal.comp ch).mul m0.smooth_u.continuous
    rw [a, ← integral_re_eq cc]
    exact intervalIntegral.integral_congr fun y _ => Complex.re_ofReal_mul _ _
  have l2 : (meanBox P₁ P₂ fun p => h₁ p.2.1 * gradient u p (1, 0)) = ∫ y in (-1 : ℝ)..1, h₁ y * deriv m y := by
    have a := congrArg Complex.re (meanBox_weight (P₁ := P₁) (P₂ := P₂) ch₁ (continuous_grad_cpt hu 1 0))
    rw [Complex.ofReal_re] at a
    have ec : ∀ y, coeff P₁ P₂ (fun p => ((gradient u p (1, 0) : ℝ) : ℂ)) (0, 0) y = deriv (coefU P₁ P₂ u (0, 0)) y := fun y => by
      change _ = deriv (coeff P₁ P₂ (cpt u 0) (0, 0)) y
      rw [deriv_coeff (isBoxField_cpt hu 0)]
      congr 1
      exact funext fun p => (fderiv_cpt hu 0 1 p).symm
    simp only [ec] at a
    have cc : Continuous fun y => (h₁ y : ℂ) * deriv (coefU P₁ P₂ u (0, 0)) y := (Complex.continuous_ofReal.comp ch₁).mul (m0.smooth_u.continuous_deriv le_rfl)
    rw [a, ← integral_re_eq cc]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [dm]
    exact Complex.re_ofReal_mul _ _
  have e2 : ∫ y in (-1 : ℝ)..1, (ν * deriv m y ^ 2 + ν * h₁ y * deriv m y - ℓ / 2 * (m y + h y) ^ 2) =
      (∫ y in (-1 : ℝ)..1, (ν * deriv m y ^ 2 - ℓ / 2 * m y ^ 2)) + ν * (∫ y in (-1 : ℝ)..1, h₁ y * deriv m y) -
        ℓ / 2 * (2 * (∫ y in (-1 : ℝ)..1, h y * m y) + ∫ y in (-1 : ℝ)..1, h y ^ 2) := by
    rw [mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)), ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
      ← intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop))]
    exact intervalIntegral.integral_congr fun y _ => by ring
  rw [e2] at key
  rw [e1] at h0
  rw [l1, l2]
  have hO : 0 ≤ ν * (∫ y in (-1 : ℝ)..1, ‖deriv (coefO P₁ P₂ u (0, 0)) y‖ ^ 2) - ℓ / 2 * ∫ y in (-1 : ℝ)..1, ‖coefO P₁ P₂ u (0, 0) y‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hP C.nonneg_ν
    have := mul_le_mul_of_nonneg_right C.rate hOo
    linarith
  linarith

end ShearStability.Cert
