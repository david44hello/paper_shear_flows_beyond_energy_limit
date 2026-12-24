-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.PipePolar
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Fourier modes on cylinders

`hat Lx a n F r` is the integral of `F (r, x, ϑ) exp(-i (a x + n ϑ))` over one period in `x` and `ϑ`. A square
integrable function whose modes all vanish is zero.
-/

@[expose] public section

namespace ShearStability.Pipe

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Real

/-! ## Square integrable functions on products -/

theorem sq_integral_norm_le {β E : Type*} [MeasurableSpace β] [NormedAddCommGroup E] {ν : Measure β}
    [IsFiniteMeasure ν] {g : β → E}
    (hg : MemLp g 2 ν) : (∫ y, ‖g y‖ ∂ν) ^ 2 ≤ ν.real univ * ∫ y, ‖g y‖ ^ 2 ∂ν := by
  have h1 : Integrable (fun y => ‖g y‖) ν := (hg.integrable one_le_two).norm
  have h2 : Integrable (fun y => ‖g y‖ ^ 2) ν := hg.integrable_norm_pow two_ne_zero
  set I := ∫ y, ‖g y‖ ∂ν with hI
  set J := ∫ y, ‖g y‖ ^ 2 ∂ν with hJ
  set M := ν.real univ with hM
  have h3 : 0 ≤ ∫ y, (M * ‖g y‖ - I) ^ 2 ∂ν := integral_nonneg fun y => sq_nonneg _
  have h4 : ∫ y, (M * ‖g y‖ - I) ^ 2 ∂ν = M ^ 2 * J - 2 * M * I * I + I ^ 2 * M := by
    have : ∀ y, (M * ‖g y‖ - I) ^ 2 = M ^ 2 * ‖g y‖ ^ 2 - 2 * M * I * ‖g y‖ + I ^ 2 := fun y => by ring
    simp_rw [this]
    rw [integral_add (f := fun y => M ^ 2 * ‖g y‖ ^ 2 - 2 * M * I * ‖g y‖) (g := fun _ => I ^ 2)
      ((h2.const_mul _).sub (h1.const_mul _)) (integrable_const _),
      integral_sub (h2.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul, integral_const]
    simp only [smul_eq_mul, ← hI, ← hJ, ← hM]
    ring
  rw [h4] at h3
  have hM0 : 0 ≤ M := measureReal_nonneg
  rcases hM0.eq_or_lt with h0 | h0
  · have : ν = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      exact (measureReal_eq_zero_iff).1 h0.symm
    simp [hI, this, ← h0]
  · have : 0 ≤ M * (M * J - I ^ 2) := by linarith
    nlinarith [nonneg_of_mul_nonneg_right this h0]

theorem memLp_section {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {F : α × β → ℂ} (hF : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => F (x, y)) 2 ν := by
  have h2 := hF.integrable_norm_pow two_ne_zero
  filter_upwards [h2.prod_right_ae, hF.aestronglyMeasurable.prodMk_left] with x hx hm
  exact (memLp_two_iff_integrable_sq_norm hm).2 hx

theorem memLp_integral_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {F : α × β → ℂ} (hF : MemLp F 2 (μ.prod ν)) {K : β → ℂ}
    (hK : Measurable K) (hK1 : ∀ y, ‖K y‖ ≤ 1) : MemLp (fun x => ∫ y, K y * F (x, y) ∂ν) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => ∫ y, K y * F (x, y) ∂ν) μ :=
    AEStronglyMeasurable.integral_prod_right' (f := fun p : α × β => K p.2 * F p)
      ((hK.comp measurable_snd).aestronglyMeasurable.mul hF.aestronglyMeasurable)
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h2 := (hF.integrable_norm_pow two_ne_zero).integral_prod_left
  refine (h2.const_mul (ν.real univ)).mono' (hm.norm.pow 2) ?_
  filter_upwards [memLp_section hF] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_trans ?_ (sq_integral_norm_le hx)
  gcongr
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) (hx.integrable one_le_two).norm
    (ae_of_all _ fun y => ?_)
  simp only [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hK1 y)

/-! ## Uniqueness on an interval -/

theorem ae_eq_zero_of_fourier {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (h : ∀ n : ℤ, ∫ x in Ioo a b, Complex.exp (-(Complex.I * ((2 * π * n / (b - a) : ℝ) * x))) * f x = 0) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), f x = 0 := by
  rw [restrict_Ioo_eq_restrict_Ioc] at hf ⊢
  have h1 : ∀ n : ℤ, fourierCoeffOn hab f n = 0 := by
    intro n
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc]
    have : ∫ x in Ioo a b, fourier (-n) (x : AddCircle (b - a)) • f x = 0 := by
      rw [← h n]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [fourier_coe_apply, smul_eq_mul]
      congr 2
      push_cast
      ring
    rw [this, smul_zero]
  have h2 := hasSum_sq_fourierCoeffOn hab hf
  simp only [h1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
  have h3 := h2.unique hasSum_zero
  rw [smul_eq_zero_iff_right (inv_ne_zero (sub_pos.2 hab).ne'), intervalIntegral.integral_of_le hab.le,
    integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (hf.integrable_norm_pow two_ne_zero)] at h3
  filter_upwards [h3] with x hx
  simpa using hx

/-! ## Modes -/

/-- The phase `exp(-i (a x + n ϑ))`. -/
noncomputable def phase (a : ℝ) (n : ℤ) (p : ℝ × ℝ) : ℂ := Complex.exp (-(Complex.I * (a * p.1 + n * p.2)))

/-- The mode of `F` with the wavenumbers `a` and `n`. -/
noncomputable def hat (Lx a : ℝ) (n : ℤ) (F : ℝ × ℝ × ℝ → ℂ) (r : ℝ) : ℂ := ∫ p, phase a n p * F (r, p) ∂around Lx

theorem continuous_phase (a : ℝ) (n : ℤ) : Continuous (phase a n) := by
  unfold phase; fun_prop

theorem norm_phase (a : ℝ) (n : ℤ) (p : ℝ × ℝ) : ‖phase a n p‖ = 1 := by
  have : -(Complex.I * (a * p.1 + n * p.2)) = ((-(a * p.1 + n * p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [phase, this, Complex.norm_exp_ofReal_mul_I]

theorem memLp_hat {Lx a : ℝ} {n : ℤ} {F : ℝ × ℝ × ℝ → ℂ} (hF : MemLp F 2 (cylMeasure Lx)) :
    MemLp (hat Lx a n F) 2 radial :=
  memLp_integral_prod hF (continuous_phase a n).measurable fun p => (norm_phase a n p).le

/-- Completeness: a square integrable function whose modes all vanish is zero. -/
theorem ae_eq_zero_of_hat {Lx : ℝ} (hLx : 0 < Lx) {F : ℝ × ℝ × ℝ → ℂ} (hF : MemLp F 2 (cylMeasure Lx))
    (h : ∀ m n : ℤ, ∀ᵐ r ∂radial, hat Lx (2 * π * m / Lx) n F r = 0) : ∀ᵐ q ∂cylMeasure Lx, F q = 0 := by
  have h' : ∀ᵐ r ∂radial, ∀ m n : ℤ, hat Lx (2 * π * m / Lx) n F r = 0 :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun n => h m n
  have key : ∀ᵐ r ∂radial, ∀ᵐ p ∂around Lx, F (r, p) = 0 := by
    filter_upwards [h', memLp_section hF] with r hr hmem
    have hG : ∀ n : ℤ, ∀ᵐ x ∂volume.restrict (Ioo 0 Lx),
        ∫ ϑ, Complex.exp (-(Complex.I * (n * ϑ))) * F (r, x, ϑ) ∂angular = 0 := by
      intro n
      have hL2 := memLp_integral_prod (K := fun ϑ : ℝ => Complex.exp (-(Complex.I * (n * ϑ)))) hmem
        (by fun_prop) (fun ϑ => by
          have : -(Complex.I * (n * ϑ)) = ((-(n * ϑ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I])
      refine ae_eq_zero_of_fourier hLx hL2 fun m => ?_
      rw [← hr m n]
      have hint : Integrable (fun p : ℝ × ℝ => phase (2 * π * m / Lx) n p * F (r, p)) (around Lx) :=
        (hmem.integrable one_le_two).bdd_mul (c := 1) (continuous_phase _ _).aestronglyMeasurable
          (ae_of_all _ fun p => (norm_phase _ _ p).le)
      unfold hat
      rw [around, integral_prod _ hint]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ϑ => ?_)
      simp only [phase, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hG' := ae_all_iff.2 hG
    have h3 : ∀ᵐ x ∂volume.restrict (Ioo 0 Lx), ∀ᵐ ϑ ∂angular, F (r, x, ϑ) = 0 := by
      filter_upwards [hG', memLp_section hmem] with x hx hmx
      refine ae_eq_zero_of_fourier (by linarith [Real.pi_pos]) hmx fun n => ?_
      rw [← hx n]
      refine integral_congr_ae (ae_of_all _ fun ϑ => ?_)
      simp only
      congr 3
      have : (2 * π * n / (π - -π) : ℝ) = n := by
        have := Real.pi_pos.ne'
        field_simp
        ring
      rw [this]
      push_cast
      ring
    have hm : AEStronglyMeasurable (fun p => F (r, p)) (around Lx) := hmem.aestronglyMeasurable
    have h4 := (Measure.ae_prod_iff_ae_ae (μ := volume.restrict (Ioo 0 Lx)) (ν := angular)
      (p := fun p => hm.mk _ p = 0) (hm.stronglyMeasurable_mk.measurable (measurableSet_singleton 0)))
    have h5 : ∀ᵐ x ∂volume.restrict (Ioo 0 Lx), ∀ᵐ ϑ ∂angular, hm.mk _ (x, ϑ) = 0 := by
      filter_upwards [h3, Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with x hx1 hx2
      filter_upwards [hx1, hx2] with ϑ h1 h2
      rw [← h2, h1]
    filter_upwards [h4.2 h5, hm.ae_eq_mk] with p h1 h2
    rw [h2, h1]
  have hm := hF.aestronglyMeasurable
  have h4 := (Measure.ae_prod_iff_ae_ae (μ := radial) (ν := around Lx)
      (p := fun p => hm.mk _ p = 0) (hm.stronglyMeasurable_mk.measurable (measurableSet_singleton 0)))
  have h5 : ∀ᵐ x ∂radial, ∀ᵐ ϑ ∂around Lx, hm.mk _ (x, ϑ) = 0 := by
    filter_upwards [key, Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with x hx1 hx2
    filter_upwards [hx1, hx2] with ϑ h1 h2
    rw [← h2, h1]
  filter_upwards [h4.2 h5, hm.ae_eq_mk] with p h1 h2
  rw [h2, h1]

end ShearStability.Pipe
