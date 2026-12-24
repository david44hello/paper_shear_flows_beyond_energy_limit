-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Pair
public import ShearStability.Couette.Data.Near0
public import ShearStability.Couette.Data.Near1
public import ShearStability.Couette.Data.Near2
public import ShearStability.Couette.Data.Near3

/-!
# Plane Couette flow: the energy form of the wavevectors with `a = 0`

The form is nonnegative at `ν = 256 / 5289`, that is at `R = 20.66015625`, for every wavevector `(0, b)` with `145/128 ≤ |b| ≤ 133/64`.
-/

@[expose] public section

namespace ShearStability.Couette

open MeasureTheory Set Cert Poiseuille
open scoped ContDiff ComplexConjugate Interval

theorem near_all {κ : ℝ} (h₁ : 145/128 ≤ κ) (h₂ : κ ≤ 133/64) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, flatDens (5289 / 256) κ v e y := by
  rcases le_total κ (161/128) with h | h0
  · exact CouData.near0_pos h₁ h hv he
  rcases le_total κ (177/128) with h | h1
  · exact CouData.near1_pos h0 h hv he
  rcases le_total κ (185/128) with h | h2
  · exact CouData.near2_pos h1 h hv he
  rcases le_total κ (193/128) with h | h3
  · exact CouData.near3_pos h2 h hv he
  rcases le_total κ (197/128) with h | h4
  · exact CouData.near4_pos h3 h hv he
  rcases le_total κ (201/128) with h | h5
  · exact CouData.near5_pos h4 h hv he
  rcases le_total κ (205/128) with h | h6
  · exact CouData.near6_pos h5 h hv he
  rcases le_total κ (209/128) with h | h7
  · exact CouData.near7_pos h6 h hv he
  rcases le_total κ (225/128) with h | h8
  · exact CouData.near8_pos h7 h hv he
  rcases le_total κ (241/128) with h | h9
  · exact CouData.near9_pos h8 h hv he
  rcases le_total κ (257/128) with h | h10
  · exact CouData.near10_pos h9 h hv he
  exact CouData.near11_pos h10 h₂ hv he

/-- The production of plane Couette flow for real functions. -/
noncomputable def rE (v e : ℝ → ℝ) : ℝ := ∫ y in (-1 : ℝ)..1, e y * v y

theorem rE_neg (v e : ℝ → ℝ) : rE v (fun y => -e y) = -rE v e := by
  rw [rE, rE, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun y _ => by ring

theorem rE_zero : rE (fun _ => 0) (fun _ => 0) = 0 := by simp [rE]

theorem integral_flat {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) (r κ : ℝ) : ∫ y in (-1 : ℝ)..1, flatDens r κ v e y = rD κ v e + r * κ * rE v e := by
  obtain ⟨c0, c1, c2⟩ := hv.conts
  obtain ⟨d0, d1⟩ := he.conts
  rw [rD, rE, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop))]
  exact intervalIntegral.integral_congr fun y _ => by simp only [flatDens]

theorem flat_split {f η : ℝ → ℂ} (hf : IsLineTest f) (hη : IsLineTest η) (b : ℝ) :
    pairProd 0 b f η = b * (rE (fun y => (f y).re) (fun y => (η y).re) + rE (fun y => (f y).im) fun y => (η y).im) := by
  have c0 := hf.smooth.continuous
  have c2 := hη.smooth.continuous
  have r0 := Complex.continuous_re.comp c0; have i0 := Complex.continuous_im.comp c0
  have r2 := Complex.continuous_re.comp c2; have i2 := Complex.continuous_im.comp c2
  simp only [Function.comp_def] at r0 i0 r2 i2
  rw [rE, rE, ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem near_nonneg {f η : ℝ → ℂ} (hf : IsLineTest f) (hη : IsLineTest η) {b : ℝ} (h₁ : 145 / 128 ≤ |b|) (h₂ : |b| ≤ 133 / 64) :
    0 ≤ 256 / 5289 * pairDiss (b ^ 2) f η + pairProd 0 b f η := by
  obtain ⟨r1, r2⟩ := isReal2_part hf
  obtain ⟨q1, q2⟩ := isReal1_part hη
  have key : ∀ {F E : ℝ → ℝ}, IsReal2 F → IsReal1 E → 0 ≤ rD |b| F E + 5289 / 256 * b * rE F E := fun hv he => by
    rcases le_total 0 b with hb | hb
    · have := near_all h₁ h₂ hv he
      rw [integral_flat hv he] at this
      rwa [abs_of_nonneg hb] at this ⊢
    · have := near_all h₁ h₂ hv he.neg
      rw [integral_flat hv he.neg, rD_neg, rE_neg] at this
      have e : |b| = -b := abs_of_nonpos hb
      calc (0 : ℝ) ≤ _ := this
        _ = _ := by rw [e]; ring
  have k1 := key r1 q1
  have k2 := key r2 q2
  rw [← sq_abs b, diss_split hf hη, flat_split hf hη]
  linarith

end ShearStability.Couette
