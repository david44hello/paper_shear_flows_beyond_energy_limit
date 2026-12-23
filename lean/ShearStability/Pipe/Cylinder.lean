-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.PipePolar
public import ShearStability.Concrete.PipeTest
public import ShearStability.Numbers.FieldModes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Pipe fields in the coordinates `x`, `r`, `ϑ`

A test field of the pipe, written with its components along the stream, the radius and the angle as a function of `(x, r, ϑ)`, is a smooth function with the periods `L`
and `2 π` that vanishes for `|r|` near `1`. So the Fourier series of the channel can be used, with the height `y` in the place of the radius and the weight `max r 0`.
-/

@[expose] public section

namespace ShearStability.Tube

open MeasureTheory Set Filter Topology Pipe Fourier Cert
open scoped ContDiff ComplexConjugate Interval

/-- The point with the coordinates `x`, `r`, `ϑ`. -/
noncomputable def tube (p : Point) : Point := (p.1, p.2.1 * Real.cos p.2.2, p.2.1 * Real.sin p.2.2)

theorem tube_eq (x r ϑ : ℝ) : tube (x, r, ϑ) = cyl (r, x, ϑ) := rfl

theorem contDiff_tube : ContDiff ℝ ∞ tube := by unfold tube; fun_prop

@[fun_prop] theorem continuous_tube : Continuous tube := contDiff_tube.continuous

/-- The mean value over the pipe. -/
noncomputable def pipeMean (L : ℝ) (f : Point → ℝ) : ℝ := (Real.pi * L)⁻¹ * ∫ p in (Domain.pipe L).cell, f p

/-! ## The change of variables -/

theorem integral_radial_Ioo {F : ℝ → ℝ} : ∫ r, F r ∂radial = ∫ r in Ioo (0 : ℝ) 1, r * F r := by
  unfold radial
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp [ENNReal.toReal_ofReal hr.1.le]

/-- The integral over one period of the angle. -/
theorem integral_angle {g : ℝ → ℝ} (hg : ∀ t, g (t + 2 * Real.pi) = g t) : ∫ t in Ioo (-Real.pi) Real.pi, g t = ∫ t in Ioc 0 (2 * Real.pi), g t := by
  have h := Function.Periodic.intervalIntegral_add_eq (f := g) (T := 2 * Real.pi) hg (-Real.pi) 0
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have e : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rwa [e, zero_add] at h

theorem integral_around {L : ℝ} {G : ℝ × ℝ → ℝ} (hG : Continuous G) (hper : ∀ x t, G (x, t + 2 * Real.pi) = G (x, t)) :
    ∫ p, G p ∂around L = ∫ h in Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi), G h := by
  have h1 : Integrable G (around L) := by
    have : around L = volume.restrict (Ioo 0 L ×ˢ Ioo (-Real.pi) Real.pi) := by
      rw [around, angular, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [this]
    exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have h2 : IntegrableOn G (Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi)) :=
    (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [around, integral_prod _ (by exact h1), Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact h2), Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact integral_angle fun t => hper x t

theorem tube_period (x r t : ℝ) : tube (x, r, t + 2 * Real.pi) = tube (x, r, t) := by simp [tube]

/-- **The integral over the pipe in the coordinates `x`, `r`, `ϑ`.** -/
theorem integral_pipe {L : ℝ} {Φ : Point → ℝ} (hΦ : Continuous Φ) :
    ∫ p in (Domain.pipe L).cell, Φ p = ∫ p in (Domain.channel L (2 * Real.pi)).cell, max p.2.1 0 * Φ (tube p) := by
  have hint : Integrable Φ (Domain.pipe L).boxMeasure := by
    obtain ⟨K, hK, hsub⟩ := (Domain.pipe L).exists_isCompact_cell_subset trivial
    exact (hΦ.continuousOn.integrableOn_compact hK).mono_set hsub
  have e1 : ∫ p in (Domain.pipe L).cell, Φ p = ∫ q, Φ (cyl q) ∂cylMeasure L := by
    change ∫ p, Φ p ∂(Domain.pipe L).boxMeasure = _
    rw [← (measurePreserving_cyl L).map_eq]
    exact integral_map (measurePreserving_cyl L).measurable.aemeasurable hΦ.aestronglyMeasurable
  have hint' : Integrable (fun q => Φ (cyl q)) (cylMeasure L) := (measurePreserving_cyl L).integrable_comp_of_integrable hint
  rw [e1]
  have e2 : ∫ q, Φ (cyl q) ∂cylMeasure L = ∫ r in Ioo (0 : ℝ) 1, r * ∫ h in Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi), Φ (tube (h.1, r, h.2)) := by
    rw [cylMeasure, integral_prod _ hint', integral_radial_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    change r * ∫ p, Φ (cyl (r, p)) ∂around L = _
    rw [integral_around (G := fun p => Φ (cyl (r, p))) (hΦ.comp (by fun_prop)) fun x t => by rw [← tube_eq, ← tube_eq, tube_period] ]
    rfl
  have cont : Continuous fun p : Point => max p.2.1 0 * Φ (tube p) := (continuous_fst.comp continuous_snd |>.max continuous_const).mul (hΦ.comp continuous_tube)
  have e3 : ∫ p in (Domain.channel L (2 * Real.pi)).cell, max p.2.1 0 * Φ (tube p) =
      ∫ y in (-1 : ℝ)..1, max y 0 * ∫ h in Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi), Φ (tube (h.1, y, h.2)) := by
    have h := integral_cell (P₁ := L) (P₂ := 2 * Real.pi) (Φ := fun p => ((max p.2.1 0 * Φ (tube p) : ℝ) : ℂ)) (Complex.continuous_ofReal.comp cont)
    have h' : ((∫ p in (Domain.channel L (2 * Real.pi)).cell, max p.2.1 0 * Φ (tube p) : ℝ) : ℂ) =
        ((∫ y in (-1 : ℝ)..1, ∫ h in Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi), max y 0 * Φ (tube (h.1, y, h.2)) : ℝ) : ℂ) := by
      refine (integral_ofReal (𝕜 := ℂ)).symm.trans (h.trans ((intervalIntegral.integral_congr fun y _ => ?_).trans intervalIntegral.integral_ofReal))
      exact integral_ofReal (𝕜 := ℂ)
    rw [Complex.ofReal_injective h']
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [integral_const_mul]
  rw [e2, e3]
  have cF : Continuous fun y : ℝ => ∫ h in Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi), Φ (tube (h.1, y, h.2)) := by
    have := continuous_parametric_integral_of_continuous (μ := volume) (f := fun (y : ℝ) (h : ℝ × ℝ) => Φ (tube (h.1, y, h.2)))
      (by exact hΦ.comp (continuous_tube.comp (by fun_prop))) (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) (s := Icc (0 : ℝ) L))
    refine this.congr fun y => ?_
    exact (setIntegral_congr_set (Measure.volume_eq_prod ℝ ℝ ▸ Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc)).symm
  have cG : Continuous fun y : ℝ => max y 0 * ∫ h in Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi), Φ (tube (h.1, y, h.2)) := (continuous_id.max continuous_const).mul cF
  rw [← intervalIntegral.integral_add_adjacent_intervals (cG.intervalIntegrable (-1) 0) (cG.intervalIntegrable 0 1), intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have z : ∫ y in (-1 : ℝ)..0, max y 0 * ∫ h in Ioc 0 L ×ˢ Ioc 0 (2 * Real.pi), Φ (tube (h.1, y, h.2)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    simp [max_eq_right hy.2]
  rw [z, zero_add]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  simp only [max_eq_left hr.1.le]

theorem pipeMean_eq {L : ℝ} {Φ : Point → ℝ} (hΦ : Continuous Φ) : pipeMean L Φ = 2 * meanBox L (2 * Real.pi) fun p => max p.2.1 0 * Φ (tube p) := by
  rw [pipeMean, integral_pipe hΦ, meanBox]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · field_simp

end ShearStability.Tube
