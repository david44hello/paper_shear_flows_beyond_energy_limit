-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Couette.Pairs
public import ShearStability.Poiseuille.Data.Line
public import ShearStability.Poiseuille.Data.Pair0
public import ShearStability.Poiseuille.Data.Pair1
public import ShearStability.Poiseuille.Data.Pair2
public import ShearStability.Poiseuille.Data.Pair3
public import ShearStability.Poiseuille.Data.Pair4
public import ShearStability.Poiseuille.Data.Pair5
public import ShearStability.Poiseuille.Data.Pair6
public import ShearStability.Poiseuille.Data.Pair7
public import ShearStability.Poiseuille.Data.Pair8
public import ShearStability.Poiseuille.Data.Pair9
public import ShearStability.Poiseuille.Data.Pair10

/-!
# Plane Poiseuille flow: a gap for oblique wavevectors

If the energy form is nonnegative for all fields that do not depend on `x`, it is coercive for every wavevector `(a, b)` with `a ≠ 0`.
-/

@[expose] public section

namespace ShearStability.Poiseuille

open MeasureTheory Set Cert Couette
open scoped ContDiff ComplexConjugate Interval

/-- Dissipation, production, and the coupling of the real and the imaginary part, for real functions. -/
noncomputable def rD (κ : ℝ) (v e : ℝ → ℝ) : ℝ := ∫ y in (-1 : ℝ)..1, (deriv (deriv v) y ^ 2 + 2 * κ ^ 2 * deriv v y ^ 2 + κ ^ 4 * v y ^ 2 + deriv e y ^ 2 + κ ^ 2 * e y ^ 2)
noncomputable def rP (v e : ℝ → ℝ) : ℝ := ∫ y in (-1 : ℝ)..1, -2 * y * (e y * v y)
noncomputable def rB (v₁ v₂ : ℝ → ℝ) : ℝ := ∫ y in (-1 : ℝ)..1, -2 * y * (deriv v₁ y * v₂ y - v₁ y * deriv v₂ y)

variable {κ : ℝ} {v v₁ v₂ e : ℝ → ℝ}

theorem _root_.ShearStability.Cert.IsReal2.conts (h : IsReal2 v) : Continuous v ∧ Continuous (deriv v) ∧ Continuous (deriv (deriv v)) := ⟨h.smooth.continuous, h.smooth'.continuous, h.smooth'.continuous_deriv le_rfl⟩
theorem _root_.ShearStability.Cert.IsReal1.conts (h : IsReal1 e) : Continuous e ∧ Continuous (deriv e) := ⟨h.smooth.continuous, h.smooth.continuous_deriv le_rfl⟩

theorem isReal1_zero : IsReal1 fun _ => (0 : ℝ) := ⟨contDiff_const, 0, one_pos, fun _ _ => rfl⟩

theorem _root_.ShearStability.Cert.IsReal2.const_mul (h : IsReal2 v) (c : ℝ) : IsReal2 fun y => c * v y := by
  have d : deriv (fun y => c * v y) = fun y => c * deriv v y := funext fun y => deriv_const_mul_field c
  obtain ⟨ρ, h1, h2⟩ := h.zero
  obtain ⟨σ, h3, h4⟩ := h.zero'
  exact ⟨contDiff_const.mul h.smooth, by rw [d]; exact contDiff_const.mul h.smooth', ⟨ρ, h1, fun y hy => by change c * v y = 0; rw [h2 y hy, mul_zero]⟩, ⟨σ, h3, fun y hy => by rw [d]; change c * deriv v y = 0; rw [h4 y hy, mul_zero]⟩⟩

theorem _root_.ShearStability.Cert.IsReal1.neg (h : IsReal1 e) : IsReal1 fun y => -e y := by
  obtain ⟨ρ, h1, h2⟩ := h.zero
  exact ⟨h.smooth.neg, ρ, h1, fun y hy => by change -e y = 0; rw [h2 y hy, neg_zero]⟩

theorem ii {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume (-1) 1 := hf.intervalIntegrable _ _

theorem rD_nonneg (κ : ℝ) (v e : ℝ → ℝ) : 0 ≤ rD κ v e := intervalIntegral.integral_nonneg (by norm_num) fun y _ => by positivity

theorem rD_zero_le (hv : IsReal2 v) (he : IsReal1 e) (κ : ℝ) : rD κ v (fun _ => 0) ≤ rD κ v e := by
  obtain ⟨c0, c1, c2⟩ := hv.conts
  obtain ⟨d0, d1⟩ := he.conts
  refine intervalIntegral.integral_mono_on (by norm_num) (ii ?_) (ii (by fun_prop)) fun y _ => ?_
  · simp only [deriv_const]; fun_prop
  · simp only [deriv_const]
    have := mul_nonneg (sq_nonneg κ) (sq_nonneg (e y))
    nlinarith [sq_nonneg (deriv e y)]

theorem rD_mul (κ c : ℝ) (v : ℝ → ℝ) : rD κ (fun y => c * v y) (fun _ => 0) = c ^ 2 * rD κ v fun _ => 0 := by
  have d : deriv (fun y => c * v y) = fun y => c * deriv v y := funext fun y => deriv_const_mul_field c
  have d2 : deriv (fun y => c * deriv v y) = fun y => c * deriv (deriv v) y := funext fun y => deriv_const_mul_field c
  rw [rD, rD, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [d, d2, deriv_const]; ring

theorem rB_mul (c : ℝ) (v₁ v₂ : ℝ → ℝ) : rB (fun y => c * v₁ y) v₂ = c * rB v₁ v₂ := by
  have d : deriv (fun y => c * v₁ y) = fun y => c * deriv v₁ y := funext fun y => deriv_const_mul_field c
  rw [rB, rB, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun y _ => by simp only [d]; ring

theorem rP_neg (v e : ℝ → ℝ) : rP v (fun y => -e y) = -rP v e := by
  rw [rP, rP, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun y _ => by ring

theorem rD_neg (κ : ℝ) (v e : ℝ → ℝ) : rD κ v (fun y => -e y) = rD κ v e := by
  have d : deriv (fun y => -e y) = fun y => -deriv e y := funext fun y => deriv.fun_neg
  exact intervalIntegral.integral_congr fun y _ => by simp only [d]; ring

theorem integral_line (hv : IsReal2 v) (he : IsReal1 e) (κ : ℝ) : ∫ y in (-1 : ℝ)..1, lineDens κ v e y = rD κ v e + 50 * κ * rP v e := by
  obtain ⟨c0, c1, c2⟩ := hv.conts
  obtain ⟨d0, d1⟩ := he.conts
  rw [rD, rP, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop))]
  exact intervalIntegral.integral_congr fun y _ => by simp only [lineDens]; ring

theorem integral_pair (hv₁ : IsReal2 v₁) (hv₂ : IsReal2 v₂) (he : IsReal1 e) (κ : ℝ) :
    ∫ y in (-1 : ℝ)..1, pairDens κ v₁ v₂ e y = 2 * rD κ v₁ (fun _ => 0) + rD κ v₂ e + 50 * κ * (rP v₂ e + 2 * rB v₁ v₂) := by
  obtain ⟨c0, c1, c2⟩ := hv₁.conts
  obtain ⟨b0, b1, b2⟩ := hv₂.conts
  obtain ⟨d0, d1⟩ := he.conts
  have k1 : Continuous fun y => 2 * (deriv (deriv v₁) y ^ 2 + 2 * κ ^ 2 * deriv v₁ y ^ 2 + κ ^ 4 * v₁ y ^ 2 + deriv (fun _ : ℝ => (0 : ℝ)) y ^ 2 + κ ^ 2 * (0 : ℝ) ^ 2) := by
    simp only [deriv_const]; fun_prop
  have e1 : 50 * κ * (rP v₂ e + 2 * rB v₁ v₂) = ∫ y in (-1 : ℝ)..1, 50 * κ * (-2 * y * (e y * v₂ y) + 2 * (-2 * y * (deriv v₁ y * v₂ y - v₁ y * deriv v₂ y))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)), intervalIntegral.integral_const_mul]; rfl
  have e2 : 2 * rD κ v₁ (fun _ => 0) = ∫ y in (-1 : ℝ)..1, 2 * (deriv (deriv v₁) y ^ 2 + 2 * κ ^ 2 * deriv v₁ y ^ 2 + κ ^ 4 * v₁ y ^ 2 + deriv (fun _ : ℝ => (0 : ℝ)) y ^ 2 + κ ^ 2 * (0 : ℝ) ^ 2) := by
    rw [intervalIntegral.integral_const_mul]; rfl
  have k2 : Continuous fun y => deriv (deriv v₂) y ^ 2 + 2 * κ ^ 2 * deriv v₂ y ^ 2 + κ ^ 4 * v₂ y ^ 2 + deriv e y ^ 2 + κ ^ 2 * e y ^ 2 := by fun_prop
  have k3 : Continuous fun y => 2 * (deriv (deriv v₁) y ^ 2 + 2 * κ ^ 2 * deriv v₁ y ^ 2 + κ ^ 4 * v₁ y ^ 2 + deriv (fun _ : ℝ => (0 : ℝ)) y ^ 2 + κ ^ 2 * (0 : ℝ) ^ 2) +
      (deriv (deriv v₂) y ^ 2 + 2 * κ ^ 2 * deriv v₂ y ^ 2 + κ ^ 4 * v₂ y ^ 2 + deriv e y ^ 2 + κ ^ 2 * e y ^ 2) := k1.add k2
  rw [e1, e2, rD, ← intervalIntegral.integral_add (ii k1) (ii k2), ← intervalIntegral.integral_add (ii k3) (ii (by fun_prop))]
  exact intervalIntegral.integral_congr fun y _ => by simp only [pairDens, deriv_const]; ring

/-! ## The two inequalities for all `κ` -/

theorem line_far (hκ : 29 / 4 ≤ κ) (v e : ℝ → ℝ) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDens κ v e y := by
  refine intervalIntegral.integral_nonneg (by norm_num) fun y hy => ?_
  have h2 : (52 : ℝ) ≤ κ ^ 2 := by nlinarith
  have h4 : (2500 : ℝ) ≤ κ ^ 4 := by nlinarith [sq_nonneg (κ ^ 2 - 52)]
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  have k1 : 0 ≤ (κ * e y - 50 * y * v y) ^ 2 := sq_nonneg _
  have k2 : 2500 * (y ^ 2 * v y ^ 2) ≤ κ ^ 4 * v y ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hy2 (sq_nonneg (v y)), mul_le_mul_of_nonneg_right h4 (sq_nonneg (v y))]
  have k3 := mul_nonneg (sq_nonneg κ) (sq_nonneg (deriv v y))
  rw [lineDens]
  nlinarith [sq_nonneg (deriv (deriv v) y), sq_nonneg (deriv e y)]

theorem pair_far (hκ : 17 / 2 ≤ κ) (v₁ v₂ e : ℝ → ℝ) : 0 ≤ ∫ y in (-1 : ℝ)..1, pairDens κ v₁ v₂ e y := by
  refine intervalIntegral.integral_nonneg (by norm_num) fun y hy => ?_
  have h2 : (72 : ℝ) ≤ κ ^ 2 := by nlinarith
  have h4 : (5000 : ℝ) ≤ κ ^ 4 := by nlinarith [sq_nonneg (κ ^ 2 - 72)]
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  have k1 : 0 ≤ (κ * e y - 50 * y * v₂ y) ^ 2 := sq_nonneg _
  have k2 : 0 ≤ (2 * κ * deriv v₁ y - 50 * y * v₂ y) ^ 2 := sq_nonneg _
  have k3 : 0 ≤ 2 * (κ * deriv v₂ y + 50 * y * v₁ y) ^ 2 := by positivity
  have k4 : 5000 * (y ^ 2 * v₂ y ^ 2) ≤ κ ^ 4 * v₂ y ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hy2 (sq_nonneg (v₂ y)), mul_le_mul_of_nonneg_right h4 (sq_nonneg (v₂ y))]
  have k5 : 5000 * (y ^ 2 * v₁ y ^ 2) ≤ κ ^ 4 * v₁ y ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hy2 (sq_nonneg (v₁ y)), mul_le_mul_of_nonneg_right h4 (sq_nonneg (v₁ y))]
  have k6 := mul_nonneg (sq_nonneg κ) (sq_nonneg (v₁ y))
  have k7 : 0 ≤ κ ^ 4 * v₁ y ^ 2 := by positivity
  rw [pairDens]
  nlinarith [sq_nonneg (deriv (deriv v₁) y), sq_nonneg (deriv (deriv v₂) y), sq_nonneg (deriv e y)]

/-- **The inequality for the real and the imaginary part, for all `κ`.** -/
theorem pair_all (h : 0 ≤ κ) (hv₁ : IsReal2 v₁) (hv₂ : IsReal2 v₂) (he : IsReal1 e) (h0 : ∫ y in (-1 : ℝ)..1, v₂ y = 0) :
    0 ≤ 2 * rD κ v₁ (fun _ => 0) + rD κ v₂ e + 50 * κ * (rP v₂ e + 2 * rB v₁ v₂) := by
  rw [← integral_pair hv₁ hv₂ he]
  rcases le_total (17 / 2) κ with h9 | h9
  · exact pair_far h9 _ _ _
  rcases le_total κ 1 with g | g
  · exact PoiData.pair0_pos h g hv₁ hv₂ he h0
  rcases le_total κ (3 / 2) with g1 | g1
  · exact PoiData.pair1_pos g g1 hv₁ hv₂ he h0
  rcases le_total κ (7 / 4) with g2 | g2
  · exact PoiData.pair2_pos g1 g2 hv₁ hv₂ he h0
  rcases le_total κ 2 with g3 | g3
  · exact PoiData.pair3_pos g2 g3 hv₁ hv₂ he h0
  rcases le_total κ (9 / 4) with g4 | g4
  · exact PoiData.pair4_pos g3 g4 hv₁ hv₂ he h0
  rcases le_total κ (5 / 2) with g5 | g5
  · exact PoiData.pair5_pos g4 g5 hv₁ hv₂ he h0
  rcases le_total κ (11 / 4) with g6 | g6
  · exact PoiData.pair6_pos g5 g6 hv₁ hv₂ he h0
  rcases le_total κ 3 with g7 | g7
  · exact PoiData.pair7_pos g6 g7 hv₁ hv₂ he h0
  rcases le_total κ 4 with g8 | g8
  · exact PoiData.pair8_pos g7 g8 hv₁ hv₂ he h0
  rcases le_total κ 6 with g10 | g10
  · exact PoiData.pair9_pos g8 g10 hv₁ hv₂ he h0
  exact PoiData.pair10_pos g10 h9 hv₁ hv₂ he h0

/-- **The form at `a = 0` outside of the critical range.** -/
theorem line_all (h : 0 ≤ κ) (hr : κ ≤ 3 / 2 ∨ 11 / 4 ≤ κ) (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ rD κ v e + 50 * κ * rP v e := by
  rw [← integral_line hv he]
  rcases le_total (29 / 4) κ with h9 | h9
  · exact line_far h9 _ _
  rcases hr with hr | hr
  · rcases le_total κ (1 / 2) with g | g
    · exact PoiData.line0_pos h g hv he
    rcases le_total κ 1 with g1 | g1
    · exact PoiData.line1_pos g g1 hv he
    rcases le_total κ (5 / 4) with g2 | g2
    · exact PoiData.line2_pos g1 g2 hv he
    exact PoiData.line3_pos g2 hr hv he
  · rcases le_total κ 3 with g | g
    · exact PoiData.line4_pos hr g hv he
    rcases le_total κ (7 / 2) with g1 | g1
    · exact PoiData.line5_pos g g1 hv he
    rcases le_total κ 4 with g2 | g2
    · exact PoiData.line6_pos g1 g2 hv he
    rcases le_total κ 5 with g3 | g3
    · exact PoiData.line7_pos g2 g3 hv he
    rcases le_total κ 6 with g4 | g4
    · exact PoiData.line8_pos g3 g4 hv he
    exact PoiData.line9_pos g4 h9 hv he

/-! ## The oblique wavevectors -/

/-- The algebra of the step from `a = 0` to `a ≠ 0`. `τ` is the tangent of half the angle. -/
theorem tau_ineq {ν κ τ Dx Dy D₁ Px Py B : ℝ} (hν : 1 / 50 ≤ ν) (hτ : τ ^ 2 ≤ 1) (hx : 0 ≤ ν * Dx + κ * Px) (hy : 0 ≤ ν * Dy - κ * Py) (hDx : 0 ≤ Dx) (hDy : 0 ≤ Dy) (h₁ : D₁ ≤ Dx)
    (hC : 0 ≤ 2 * (τ ^ 2 * D₁) + Dy + 50 * κ * (Py + 2 * (τ * B))) :
    (ν - 1 / 50) * τ ^ 2 * (Dx + Dy) ≤ (1 + τ ^ 2) * (ν * (Dx + Dy)) + 2 * τ * κ * B + (1 - τ ^ 2) * (κ * (Px + Py)) := by
  have ht : 0 ≤ τ ^ 2 := sq_nonneg τ
  have a1 := mul_nonneg (sub_nonneg.2 hτ) hx
  have a2 := mul_nonneg ht hy
  have a3 := mul_nonneg (sub_nonneg.2 hν) (mul_nonneg ht hDx)
  have a4 := mul_nonneg (sub_nonneg.2 hν) (mul_nonneg (sub_nonneg.2 hτ) hDy)
  have a5 := mul_nonneg ht (sub_nonneg.2 h₁)
  nlinarith

/-! ## Complex pairs -/

variable {f g η : ℝ → ℂ}

/-- The production `⟨U' u, v⟩` for `U = 1 - y²`, multiplied by `a² + b²`. -/
noncomputable def prodW (a b : ℝ) (f η : ℝ → ℂ) : ℝ := ∫ y in (-1 : ℝ)..1, -2 * y * ((Complex.I * a * deriv f y + b * η y) * conj (f y)).re

theorem deriv_part (hf : IsLineTest f) : (deriv fun y => (f y).re) = (fun y => (deriv f y).re) ∧ (deriv fun y => (f y).im) = fun y => (deriv f y).im :=
  ⟨funext fun y => deriv_re (hf.smooth.of_le (by simp)) y, funext fun y => deriv_im (hf.smooth.of_le (by simp)) y⟩

theorem isReal2_part (hf : IsLineTest f) : IsReal2 (fun y => (f y).re) ∧ IsReal2 fun y => (f y).im := by
  have hd := test_deriv hf
  obtain ⟨ρ, h1, h2⟩ := hf.zero_near_walls
  obtain ⟨σ, h3, h4⟩ := hd.zero_near_walls
  have s0 : ContDiff ℝ 1 f := hf.smooth.of_le (by simp)
  have s1 : ContDiff ℝ 1 (deriv f) := hd.smooth.of_le (by simp)
  obtain ⟨e1, e2⟩ := deriv_part hf
  exact ⟨⟨contDiff_re s0, by rw [e1]; exact contDiff_re s1, ⟨ρ, h1, fun y hy => by change (f y).re = 0; rw [h2 y hy]; rfl⟩, ⟨σ, h3, fun y hy => by rw [e1]; change (deriv f y).re = 0; rw [h4 y hy]; rfl⟩⟩,
    ⟨contDiff_im s0, by rw [e2]; exact contDiff_im s1, ⟨ρ, h1, fun y hy => by change (f y).im = 0; rw [h2 y hy]; rfl⟩, ⟨σ, h3, fun y hy => by rw [e2]; change (deriv f y).im = 0; rw [h4 y hy]; rfl⟩⟩⟩

theorem isReal1_part (hf : IsLineTest f) : IsReal1 (fun y => (f y).re) ∧ IsReal1 fun y => (f y).im :=
  ⟨⟨(isReal2_part hf).1.smooth, (isReal2_part hf).1.zero⟩, ⟨(isReal2_part hf).2.smooth, (isReal2_part hf).2.zero⟩⟩

theorem sqNorm_split_re (hf : Continuous f) : sqNorm f = (∫ y in (-1 : ℝ)..1, (f y).re ^ 2) + ∫ y in (-1 : ℝ)..1, (f y).im ^ 2 := by
  have c1 : Continuous fun y => (f y).re ^ 2 := (Complex.continuous_re.comp hf).pow 2
  have c2 : Continuous fun y => (f y).im ^ 2 := (Complex.continuous_im.comp hf).pow 2
  rw [sqNorm, ← intervalIntegral.integral_add (ii c1) (ii c2)]
  exact intervalIntegral.integral_congr fun y _ => by simp only [Complex.sq_norm, Complex.normSq_apply]; ring

theorem rD_eq (hv : IsReal2 v) (he : IsReal1 e) (κ : ℝ) : rD κ v e = (∫ y in (-1 : ℝ)..1, deriv (deriv v) y ^ 2) + 2 * κ ^ 2 * (∫ y in (-1 : ℝ)..1, deriv v y ^ 2) +
    κ ^ 4 * (∫ y in (-1 : ℝ)..1, v y ^ 2) + (∫ y in (-1 : ℝ)..1, deriv e y ^ 2) + κ ^ 2 * ∫ y in (-1 : ℝ)..1, e y ^ 2 := by
  obtain ⟨c0, c1, c2⟩ := hv.conts
  obtain ⟨d0, d1⟩ := he.conts
  rw [rD, intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)), intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)), intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop))]
  simp only [intervalIntegral.integral_const_mul]

theorem diss_split (hf : IsLineTest f) (hη : IsLineTest η) (κ : ℝ) :
    pairDiss (κ ^ 2) f η = rD κ (fun y => (f y).re) (fun y => (η y).re) + rD κ (fun y => (f y).im) fun y => (η y).im := by
  have hd := test_deriv hf
  rw [rD_eq (isReal2_part hf).1 (isReal1_part hη).1, rD_eq (isReal2_part hf).2 (isReal1_part hη).2, (deriv_part hf).1, (deriv_part hf).2, (deriv_part hd).1, (deriv_part hd).2,
    (deriv_part hη).1, (deriv_part hη).2, pairDiss, sqNorm_split_re (test_deriv hd).smooth.continuous, sqNorm_split_re hd.smooth.continuous, sqNorm_split_re hf.smooth.continuous,
    sqNorm_split_re (test_deriv hη).smooth.continuous, sqNorm_split_re hη.smooth.continuous]
  ring

theorem prod_split (hf : IsLineTest f) (hη : IsLineTest η) (a b : ℝ) : prodW a b f η = a * rB (fun y => (f y).re) (fun y => (f y).im) +
    b * (rP (fun y => (f y).re) (fun y => (η y).re) + rP (fun y => (f y).im) fun y => (η y).im) := by
  have c0 := hf.smooth.continuous
  have c1 := (test_deriv hf).smooth.continuous
  have c2 := hη.smooth.continuous
  have r0 := Complex.continuous_re.comp c0; have i0 := Complex.continuous_im.comp c0
  have r1 := Complex.continuous_re.comp c1; have i1 := Complex.continuous_im.comp c1
  have r2 := Complex.continuous_re.comp c2; have i2 := Complex.continuous_im.comp c2
  simp only [Function.comp_def] at r0 i0 r1 i1 r2 i2
  rw [rB, rP, rP, (deriv_part hf).1, (deriv_part hf).2, ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)), ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop))]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem exists_phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (u * z).im = 0 := by
  by_cases h : z = 0
  · exact ⟨1, norm_one, by simp [h]⟩
  · have h0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h
    refine ⟨conj z * ((‖z‖⁻¹ : ℝ) : ℂ), ?_, ?_⟩
    · rw [norm_mul, RCLike.norm_conj, Complex.norm_real, norm_inv, norm_norm, mul_inv_cancel₀ h0]
    · rw [show conj z * ((‖z‖⁻¹ : ℝ) : ℂ) * z = ((‖z‖⁻¹ : ℝ) : ℂ) * (conj z * z) by ring, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]

theorem isLineTest_mul (c : ℂ) (hf : IsLineTest f) : IsLineTest fun y => c * f y := by
  obtain ⟨ρ, h1, h2⟩ := hf.zero_near_walls
  exact ⟨contDiff_const.mul hf.smooth, ρ, h1, fun y hy => by rw [h2 y hy, mul_zero]⟩

theorem deriv_mul_const_left (c : ℂ) (f : ℝ → ℂ) : (deriv fun y => c * f y) = fun y => c * deriv f y := funext fun y => deriv_const_mul_field c

theorem sqNorm_phase {u : ℂ} (hu : ‖u‖ = 1) (f : ℝ → ℂ) : sqNorm (fun y => u * f y) = sqNorm f := by simp only [sqNorm, norm_mul, hu, one_mul]

theorem diss_phase {u : ℂ} (hu : ‖u‖ = 1) (s : ℝ) (f η : ℝ → ℂ) : pairDiss s (fun y => u * f y) (fun y => u * η y) = pairDiss s f η := by
  rw [pairDiss, deriv_mul_const_left, deriv_mul_const_left, deriv_mul_const_left, sqNorm_phase hu, sqNorm_phase hu, sqNorm_phase hu, sqNorm_phase hu, sqNorm_phase hu]; rfl

theorem prod_phase {u : ℂ} (hu : ‖u‖ = 1) (a b : ℝ) (f η : ℝ → ℂ) : prodW a b (fun y => u * f y) (fun y => u * η y) = prodW a b f η := by
  have h : u * conj u = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  rw [prodW, deriv_mul_const_left]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have e : (Complex.I * a * (u * deriv f y) + b * (u * η y)) * conj (u * f y) = (Complex.I * a * deriv f y + b * η y) * conj (f y) := by
    rw [map_mul]; linear_combination ((Complex.I * a * deriv f y + b * η y) * conj (f y)) * h
  simp only [e]

theorem isLineTest_neg (hf : IsLineTest f) : IsLineTest fun y => -f y := by
  have := isLineTest_mul (-1) hf; simpa using this

theorem diss_neg (s : ℝ) (f η : ℝ → ℂ) : pairDiss s f (fun y => -η y) = pairDiss s f η := by
  have d : (deriv fun y => -η y) = fun y => -deriv η y := funext fun y => deriv.fun_neg
  rw [pairDiss, pairDiss, d]; simp only [sqNorm, norm_neg]

theorem prod_neg (a b : ℝ) (f η : ℝ → ℂ) : prodW a (-b) f (fun y => -η y) = prodW a b f η :=
  intervalIntegral.integral_congr fun y _ => by
    have : (Complex.I * a * deriv f y + ((-b : ℝ) : ℂ) * -η y) = Complex.I * a * deriv f y + b * η y := by push_cast; ring
    simp only [this]

/-- A real pair as a complex one. -/
theorem isLineTest_ofReal (hf : IsLineTest f) : IsLineTest (fun y => (((f y).re : ℝ) : ℂ)) ∧ IsLineTest fun y => (((f y).im : ℝ) : ℂ) := by
  obtain ⟨ρ, h1, h2⟩ := hf.zero_near_walls
  exact ⟨⟨Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hf.smooth), ρ, h1, fun y hy => by rw [h2 y hy]; simp⟩,
    ⟨Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp hf.smooth), ρ, h1, fun y hy => by rw [h2 y hy]; simp⟩⟩

theorem rD_zero (κ : ℝ) : rD κ (fun _ => 0) (fun _ => 0) = 0 := by simp [rD]
theorem rP_zero_right (v : ℝ → ℝ) : rP v (fun _ => 0) = 0 := by simp [rP]
theorem rP_zero_left (e : ℝ → ℝ) : rP (fun _ => 0) e = 0 := by simp [rP]
theorem rB_zero_left (v : ℝ → ℝ) : rB (fun _ => 0) v = 0 := by simp [rB]

/-- The form at `a = 0` for real pairs. -/
theorem real_nonneg {ν κ : ℝ} (hall : ∀ f η, IsLineTest f → IsLineTest η → 0 ≤ ν * pairDiss (κ ^ 2) f η + prodW 0 κ f η) {F E : ℝ → ℝ} (hF : IsLineTest fun y => (F y : ℂ))
    (hE : IsLineTest fun y => (E y : ℂ)) : 0 ≤ ν * rD κ F E + κ * rP F E ∧ 0 ≤ ν * rD κ F E - κ * rP F E := by
  have key : ∀ {E : ℝ → ℝ}, (IsLineTest fun y => (E y : ℂ)) → 0 ≤ ν * rD κ F E + κ * rP F E := fun {E} hE => by
    have h := hall _ _ hF hE
    rw [diss_split hF hE, prod_split hF hE] at h
    simp only [Complex.ofReal_re, Complex.ofReal_im, rD_zero, rP_zero_left, add_zero, zero_mul, zero_add] at h
    exact h
  refine ⟨key hE, ?_⟩
  have h := key (E := fun y => -E y) (by have := isLineTest_neg hE; simpa using this)
  rw [rD_neg, rP_neg] at h
  linarith

/-- The step for `b ≥ 0` and a field with a real moment. -/
theorem oblique_step {ν a b κ : ℝ} (hν : 1 / 50 ≤ ν) (hκ : 0 < κ) (hκ2 : κ ^ 2 = a ^ 2 + b ^ 2) (hb : 0 ≤ b)
    (hall : ∀ f η, IsLineTest f → IsLineTest η → 0 ≤ ν * pairDiss (κ ^ 2) f η + prodW 0 κ f η) (hf : IsLineTest f) (hη : IsLineTest η) (h0 : ∫ y in (-1 : ℝ)..1, (f y).im = 0) :
    (ν - 1 / 50) * (a / (κ + b)) ^ 2 * ((κ + b) / (2 * κ)) * pairDiss (κ ^ 2) f η ≤ ν * pairDiss (κ ^ 2) f η + prodW a b f η := by
  obtain ⟨r1, r2⟩ := isReal2_part hf
  obtain ⟨q1, q2⟩ := isReal1_part hη
  obtain ⟨o1, o2⟩ := isLineTest_ofReal hf
  obtain ⟨p1, p2⟩ := isLineTest_ofReal hη
  have hT : 0 < κ + b := by linarith
  set τ := a / (κ + b) with hτ
  have ht : τ ^ 2 ≤ 1 := by
    rw [hτ, div_pow, div_le_one (by positivity)]
    nlinarith
  have hx := (real_nonneg hall o1 p1).1
  have hy := (real_nonneg hall o2 p2).2
  have hC := pair_all hκ.le (r1.const_mul τ) r2 q2 h0
  rw [rD_mul, rB_mul] at hC
  have key := tau_ineq (B := rB (fun y => (f y).re) fun y => (f y).im) hν ht hx hy (rD_nonneg _ _ _) (rD_nonneg _ _ _) (rD_zero_le r1 q1 κ) hC
  rw [diss_split hf hη, prod_split hf hη]
  set Dx := rD κ (fun y => (f y).re) fun y => (η y).re
  set Dy := rD κ (fun y => (f y).im) fun y => (η y).im
  set Px := rP (fun y => (f y).re) fun y => (η y).re
  set Py := rP (fun y => (f y).im) fun y => (η y).im
  set B := rB (fun y => (f y).re) fun y => (f y).im
  have hc : 0 ≤ (κ + b) / (2 * κ) := by positivity
  have e1 : (1 + τ ^ 2) * ((κ + b) / (2 * κ)) = 1 := by rw [hτ]; field_simp; linear_combination -hκ2
  have e2 : 2 * τ * κ * ((κ + b) / (2 * κ)) = a := by rw [hτ]; field_simp
  have e3 : (1 - τ ^ 2) * κ * ((κ + b) / (2 * κ)) = b := by rw [hτ]; field_simp; linear_combination hκ2
  have h := mul_le_mul_of_nonneg_left key hc
  generalize (κ + b) / (2 * κ) = c at *
  have e4 : c * ((1 + τ ^ 2) * (ν * (Dx + Dy)) + 2 * τ * κ * B + (1 - τ ^ 2) * (κ * (Px + Py))) = ν * (Dx + Dy) + (a * B + b * (Px + Py)) := by
    linear_combination (ν * (Dx + Dy)) * e1 + B * e2 + (Px + Py) * e3
  rw [e4] at h
  linarith

/-- **A gap for every wavevector with `a ≠ 0`.** -/
theorem exists_gap_oblique {ν : ℝ} (hν : 1 / 50 < ν) (hall : ∀ b ≠ 0, ∀ f η, IsLineTest f → IsLineTest η → 0 ≤ ν * pairDiss (b ^ 2) f η + prodW 0 b f η) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃ ε > 0, ∀ f η, IsLineTest f → IsLineTest η → ε * pairDiss (a ^ 2 + b ^ 2) f η ≤ ν * pairDiss (a ^ 2 + b ^ 2) f η + prodW a b f η := by
  have hs : 0 < a ^ 2 + b ^ 2 := by positivity
  set κ := √(a ^ 2 + b ^ 2) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.2 hs
  have hκ2 : κ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hs.le
  have hT : 0 < κ + |b| := by positivity
  refine ⟨(ν - 1 / 50) * (a / (κ + |b|)) ^ 2 * ((κ + |b|) / (2 * κ)), by have := sub_pos.2 hν; positivity, fun f η hf hη => ?_⟩
  rw [← hκ2]
  -- the moment is made real
  obtain ⟨u, hu, hu0⟩ := exists_phase (∫ y in (-1 : ℝ)..1, f y)
  have h0 : ∫ y in (-1 : ℝ)..1, (u * f y).im = 0 := by
    have hc : Continuous fun y => u * f y := continuous_const.mul hf.smooth.continuous
    have h1 : ∫ y in (-1 : ℝ)..1, (u * f y).im = (∫ y in (-1 : ℝ)..1, u * f y).im := Complex.imCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)
    rw [h1, intervalIntegral.integral_const_mul, hu0]
  have hf' := isLineTest_mul u hf
  have hη' := isLineTest_mul u hη
  have hk := hall κ hκ0.ne'
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb]
    have h := oblique_step (a := a) hν.le hκ0 hκ2 hb hk hf' hη' h0
    rwa [diss_phase hu, prod_phase hu] at h
  · rw [abs_of_nonpos hb]
    have h := oblique_step (a := a) (b := -b) hν.le hκ0 (by rw [hκ2]; ring) (by linarith) hk hf' (isLineTest_neg hη') h0
    rwa [diss_neg, prod_neg, diss_phase hu, prod_phase hu] at h

/-! ## The wavevectors with `a = 0` -/

theorem split_zero (hf : IsLineTest f) (hη : IsLineTest η) (b : ℝ)
    (h : ∀ {F E : ℝ → ℝ}, (F = (fun y => (f y).re) ∨ F = fun y => (f y).im) → IsReal2 F → IsReal1 E → 0 ≤ rD |b| F E + 50 * |b| * rP F E) :
    0 ≤ 1 / 50 * pairDiss (b ^ 2) f η + prodW 0 b f η := by
  obtain ⟨r1, r2⟩ := isReal2_part hf
  obtain ⟨q1, q2⟩ := isReal1_part hη
  have key : ∀ {F E : ℝ → ℝ}, (F = (fun y => (f y).re) ∨ F = fun y => (f y).im) → IsReal2 F → IsReal1 E → 0 ≤ rD |b| F E + 50 * b * rP F E := fun hF hv he => by
    rcases le_total 0 b with hb | hb
    · have := h hF hv he; rwa [abs_of_nonneg hb] at this ⊢
    · have := h hF hv he.neg
      rw [rD_neg, rP_neg] at this
      have e : |b| = -b := abs_of_nonpos hb
      calc (0 : ℝ) ≤ _ := this
        _ = _ := by rw [e]; ring
  have k1 := key (Or.inl rfl) r1 q1
  have k2 := key (Or.inr rfl) r2 q2
  rw [← sq_abs b, diss_split hf hη, prod_split hf hη]
  linarith

/-- On the kernel of the moment the form at `ν = 1 / 50` is nonnegative. -/
theorem kernel_nonneg (hf : IsLineTest f) (hη : IsLineTest η) (h0 : ∫ y in (-1 : ℝ)..1, f y = 0) (b : ℝ) : 0 ≤ 1 / 50 * pairDiss (b ^ 2) f η + prodW 0 b f η := by
  refine split_zero hf hη b fun {F E} hF hv he => ?_
  have hF0 : ∫ y in (-1 : ℝ)..1, F y = 0 := by
    rcases hF with rfl | rfl
    · have h1 : ∫ y in (-1 : ℝ)..1, (f y).re = (∫ y in (-1 : ℝ)..1, f y).re := Complex.reCLM.intervalIntegral_comp_comm (hf.smooth.continuous.intervalIntegrable _ _)
      rw [h1, h0]; rfl
    · have h1 : ∫ y in (-1 : ℝ)..1, (f y).im = (∫ y in (-1 : ℝ)..1, f y).im := Complex.imCLM.intervalIntegral_comp_comm (hf.smooth.continuous.intervalIntegrable _ _)
      rw [h1, h0]; rfl
  have hz : IsReal2 fun _ => (0 : ℝ) := by have := hv.const_mul 0; simpa using this
  have h := pair_all (abs_nonneg b) hz hv he hF0
  rw [rD_zero, rB_zero_left] at h
  linarith

/-- For small and for large `b` it is nonnegative on all fields. -/
theorem far_nonneg (hf : IsLineTest f) (hη : IsLineTest η) {b : ℝ} (hb : |b| ≤ 3 / 2 ∨ 11 / 4 ≤ |b|) : 0 ≤ 1 / 50 * pairDiss (b ^ 2) f η + prodW 0 b f η :=
  split_zero hf hη b fun _ hv he => line_all (abs_nonneg b) hb hv he

end ShearStability.Poiseuille
