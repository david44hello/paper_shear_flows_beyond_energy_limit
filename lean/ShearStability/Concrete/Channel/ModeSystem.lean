-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import ShearStability.Mode.Wall
public import ShearStability.Mode.Continuation

/-!
# One mode of a neutral critical field of the channel, seen from either wall
-/

@[expose] public section

namespace ShearStability.Channel

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate

/-- The coefficients of a mode of the channel, with the wall at `y = 1`. -/
noncomputable def coeff (a b : ℝ) : Mode.Coeff := ⟨-1, 1, a, fun _ => b, fun _ => 1⟩

/-- A mode with wavenumbers `a`, `b` that vanishes at both walls and solves the skew equation and the critical equation.
`dU` is the slope of the profile `U`. -/
structure IsNeutralMode (a b θ ν q : ℝ) (U dU : ℝ → ℝ) (f g : ℝ → Fin 3 → ℂ) : Prop where
  integrable : ∀ i, IntervalIntegrable (fun t => g t i) volume (-1) 1
  eq_integral : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ i, f y i = -∫ t in y..1, g t i
  total : ∀ i, ∫ t in (-1 : ℝ)..1, g t i = 0
  divergence_eq_zero : ∀ᵐ y ∂volume.restrict (Ioo (-1 : ℝ) 1), g y 1 + Complex.I * (a * f y 0 + b * f y 2) = 0
  skew : ∀ φ, (coeff a b).IsTest φ → ∫ y in (-1 : ℝ)..1,
    ((Complex.I * (θ + a * U y) * f y 0 + (dU y / 2 - q) * f y 1) * conj (φ y 0)
      + (Complex.I * (θ + a * U y) * f y 1 - (dU y / 2 - q) * f y 0) * conj (φ y 1)
      + Complex.I * (θ + a * U y) * f y 2 * conj (φ y 2)) = 0
  critical : ∀ φ, (coeff a b).IsTest φ → ∫ y in (-1 : ℝ)..1,
    ((∑ i, (g y i * conj (deriv (fun t => φ t i) y) + (a ^ 2 + b ^ 2) * f y i * conj (φ y i)))
      + dU y / (2 * ν) * (f y 0 * conj (φ y 1) + f y 1 * conj (φ y 0))) = 0

variable {a b θ ν q : ℝ} {U dU : ℝ → ℝ} {f g : ℝ → Fin 3 → ℂ}

theorem IsNeutralMode.isMode (h : IsNeutralMode a b θ ν q U dU f g) : (coeff a b).IsMode f g where
  integrable y hy hy' i := (h.integrable i).mono_set (by
    simp only [coeff] at hy hy' ⊢
    rw [uIcc_of_le hy'.le, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_left hy.le)
  eq_integral y hy hy' i := h.eq_integral y ⟨hy.le, hy'⟩ i
  divergence_eq_zero := by
    simp only [coeff]
    filter_upwards [h.divergence_eq_zero] with y hy
    simpa using hy

theorem coeff_regular (hab : a ≠ 0 ∨ b ≠ 0) : (coeff a b).Regular where
  lt := by simp [coeff]
  smooth_b := contDiffOn_const
  smooth_ρ := contDiffOn_const
  ρ_pos y _ := by simp [coeff]
  wavevector y _ := hab

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by
  exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

theorem one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := by
  exact WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤)

/-- The matrix of the critical equation. -/
noncomputable def criticalMatrix (a b ν : ℝ) (dU : ℝ → ℝ) (y : ℝ) : Fin 3 → Fin 3 → ℂ :=
  ![![a ^ 2 + b ^ 2, dU y / (2 * ν), 0], ![dU y / (2 * ν), a ^ 2 + b ^ 2, 0], ![0, 0, a ^ 2 + b ^ 2]]

/-- The mode vanishes if the slope of the profile is not zero at the wall `y = 1`. -/
theorem IsNeutralMode.eq_zero_right (h : IsNeutralMode a b θ ν q U dU f g) (hU : ContDiffOn ℝ ∞ U (Icc (-1) 1))
    (hdU : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt U (dU y) (Icc (-1) 1) y) (hwall : dU 1 ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0)
    (htilt : a ≠ 0 ∨ ∃ y ∈ Ioo (-1 : ℝ) 1, dU y / 2 - q ≠ 0) : ∀ y ∈ Ioo (-1 : ℝ) 1, f y = 0 := by
  have hunique : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hdU' : ContDiffOn ℝ ∞ dU (Icc (-1) 1) := by
    refine ContDiffOn.congr (f := derivWithin U (Icc (-1) 1)) (hU.derivWithin hunique (by simp)) fun y hy => ?_
    exact ((hdU y hy).derivWithin (hunique y hy)).symm
  have hsub : Ioc (coeff a b).α (coeff a b).β ⊆ Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self
  have hsub' : ContDiffOn ℝ ∞ dU (Ioc (coeff a b).α (coeff a b).β) := hdU'.mono hsub
  obtain ⟨y₁, y₂, h₁, h₁₂, h₂, hzero⟩ := Mode.exists_interval_eq_zero (coeff a b) (coeff_regular hab) U
    (fun y => dU y / 2 - q) θ (dU 1) ((hU.mono hsub).of_le two_le_infty)
    (((hsub'.div_const 2).sub contDiffOn_const).of_le one_le_infty)
    ((hdU 1 (by simp)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num))) hwall htilt h.isMode
    (fun φ hφ => by
      rw [← h.skew φ hφ]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp [coeff])
  have hall := Mode.eq_zero_of_eq_zero_on_interval (coeff a b) (coeff_regular hab) (criticalMatrix a b ν dU)
    (fun i j => by
      have hc : ContinuousOn (fun y => (dU y : ℂ) / (2 * ν)) (Ioc (coeff a b).α (coeff a b).β) :=
        (Complex.continuous_ofReal.comp_continuousOn hsub'.continuousOn).div_const _
      fin_cases i <;> fin_cases j <;> simp [criticalMatrix, continuousOn_const, hc]) h.isMode
    (fun φ hφ => by
      rw [← h.critical φ hφ]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [coeff, criticalMatrix, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.ofReal_one]
      ring) h₁ h₁₂ h₂ hzero
  exact fun y hy => hall y (Ioo_subset_Ioc_self hy)

/-- The reflection `y ↦ -y` of a vector field. -/
def reflect (φ : ℝ → Fin 3 → ℂ) (y : ℝ) : Fin 3 → ℂ := ![φ (-y) 0, -φ (-y) 1, φ (-y) 2]

theorem deriv_reflect (φ : ℝ → Fin 3 → ℂ) (y : ℝ) (i : Fin 3) :
    deriv (fun t => reflect φ t i) y = ![-1, 1, -1] i * deriv (fun t => φ t i) (-y) := by
  fin_cases i
  · simpa [reflect] using deriv_comp_neg (fun t => φ t 0) y
  · simpa [reflect] using congrArg Neg.neg (deriv_comp_neg (fun t => φ t 1) y)
  · simpa [reflect] using deriv_comp_neg (fun t => φ t 2) y

theorem isTest_reflect {φ : ℝ → Fin 3 → ℂ} (hφ : (coeff a b).IsTest φ) : (coeff a b).IsTest (reflect φ) where
  smooth := by
    rw [contDiff_pi]
    intro i
    have h : ∀ j, ContDiff ℝ ∞ fun y => φ (-y) j := fun j => (contDiff_pi.1 hφ.smooth j).comp contDiff_neg
    fin_cases i
    · exact h 0
    · exact (h 1).neg
    · exact h 2
  support := by
    obtain ⟨y₁, y₂, h₁, h₂, h⟩ := hφ.support
    simp only [coeff] at h₁ h₂ ⊢
    refine ⟨-y₂, -y₁, by linarith, by linarith, fun y hy => ?_⟩
    have := h (-y) fun hy' => hy ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
    funext i
    fin_cases i <;> simp [reflect, this]
  divergence_eq_zero y hy hy' := by
    have h := hφ.divergence_eq_zero (-y) (by simp only [coeff] at hy' ⊢; linarith) (by simp only [coeff] at hy ⊢; linarith)
    have hd := deriv_reflect φ y 1
    simp only [coeff, Complex.ofReal_one, one_mul, mul_one] at h ⊢
    rw [hd]
    simpa [reflect] using h

theorem integral_reflect (F : ℝ → ℂ) : ∫ y in (-1 : ℝ)..1, F (-y) = ∫ y in (-1 : ℝ)..1, F y := by
  rw [intervalIntegral.integral_comp_neg, neg_neg]

theorem intervalIntegrable_reflect {F : ℝ → ℂ} (hF : IntervalIntegrable F volume (-1) 1) :
    IntervalIntegrable (fun y => F (-y)) volume (-1) 1 := by
  have := (IntervalIntegrable.iff_comp_neg (by simp)).1 hF
  rw [neg_neg] at this
  exact this.symm

theorem IsNeutralMode.reflect (h : IsNeutralMode a b θ ν q U dU f g) :
    IsNeutralMode a b θ ν (-q) (fun y => U (-y)) (fun y => -dU (-y)) (reflect f)
      (fun y i => ![-1, 1, -1] i * g (-y) i) where
  integrable i := (intervalIntegrable_reflect (h.integrable i)).const_mul _
  eq_integral y hy i := by
    have hy' : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hsplit : ∀ i, ∫ t in y..1, g (-t) i = f (-y) i := fun i => by
      have hsub : ∀ {s t : ℝ}, s ∈ Icc (-1 : ℝ) 1 → t ∈ Icc (-1 : ℝ) 1 →
          IntervalIntegrable (fun t => g t i) volume s t := fun hs ht => (h.integrable i).mono_set (by
        rw [uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
        exact ordConnected_Icc.uIcc_subset hs ht)
      have hsum := intervalIntegral.integral_add_adjacent_intervals
        (hsub (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by simp) hy') (hsub hy' (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by simp))
      rw [h.total] at hsum
      rw [intervalIntegral.integral_comp_neg fun t => g t i, h.eq_integral _ hy']
      exact eq_neg_of_add_eq_zero_left hsum
    simp only [intervalIntegral.integral_const_mul, hsplit]
    fin_cases i <;> simp [Channel.reflect]
  total i := by
    rw [intervalIntegral.integral_const_mul, integral_reflect fun t => g t i, h.total, mul_zero]
  divergence_eq_zero := by
    have hd := h.divergence_eq_zero
    rw [ae_restrict_iff' measurableSet_Ioo] at hd ⊢
    filter_upwards [(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hd] with y hy hy'
    simpa [Channel.reflect] using hy ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
  skew φ hφ := by
    have := h.skew _ (isTest_reflect hφ)
    rw [← integral_reflect] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp [Channel.reflect]
    ring
  critical φ hφ := by
    have := h.critical _ (isTest_reflect hφ)
    rw [← integral_reflect] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [deriv_reflect]
    simp [Channel.reflect, Fin.sum_univ_three]
    ring

/-- The mode vanishes if the slope of the profile is not zero at one of the walls. -/
theorem IsNeutralMode.eq_zero (h : IsNeutralMode a b θ ν q U dU f g) (hU : ContDiffOn ℝ ∞ U (Icc (-1) 1))
    (hdU : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt U (dU y) (Icc (-1) 1) y) (hwall : dU (-1) ≠ 0 ∨ dU 1 ≠ 0)
    (hab : a ≠ 0 ∨ b ≠ 0) (htilt : a ≠ 0 ∨ ∃ y ∈ Ioo (-1 : ℝ) 1, dU y / 2 - q ≠ 0) :
    ∀ y ∈ Ioo (-1 : ℝ) 1, f y = 0 := by
  rcases hwall with hwall | hwall
  · have hneg : MapsTo (fun y : ℝ => -y) (Icc (-1) 1) (Icc (-1) 1) := fun y hy =>
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hrefl := h.reflect.eq_zero_right (hU.comp contDiff_neg.contDiffOn hneg)
      (fun y hy => by
        simpa [Function.comp_def] using (hdU (-y) (hneg hy)).scomp y (hasDerivAt_neg y).hasDerivWithinAt hneg)
      (neg_ne_zero.2 hwall) hab (htilt.imp_right fun ⟨y, hy, hne⟩ =>
        ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, fun h0 => hne (by rw [neg_neg] at h0; linarith)⟩)
    intro y hy
    have h0 := hrefl (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    funext i
    have hi := congrFun h0 i
    fin_cases i <;> simpa [Channel.reflect] using hi
  · exact h.eq_zero_right hU hdU hwall hab htilt

end ShearStability.Channel
