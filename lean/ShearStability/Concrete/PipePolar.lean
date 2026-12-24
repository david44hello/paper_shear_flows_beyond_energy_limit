-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Defs.All
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cylindrical coordinates in the pipe
-/

@[expose] public section

namespace ShearStability.Pipe

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Real

/-- The point with the cylindrical coordinates `(r, x, ϑ)`. -/
noncomputable def cyl (q : ℝ × ℝ × ℝ) : Point := (q.2.1, q.1 * Real.cos q.2.2, q.1 * Real.sin q.2.2)

/-- The measure `r dr` on `(0, 1)`. -/
noncomputable def radial : Measure ℝ := (volume.restrict (Ioo 0 1)).withDensity fun r => ENNReal.ofReal r

/-- The measure `dϑ` on `(-π, π)`. -/
noncomputable def angular : Measure ℝ := volume.restrict (Ioo (-π) π)

/-- The measure `dx dϑ` on one period. -/
noncomputable def around (Lx : ℝ) : Measure (ℝ × ℝ) := (volume.restrict (Ioo 0 Lx)).prod angular

/-- The measure `r dr dx dϑ` of the box in cylindrical coordinates. -/
noncomputable def cylMeasure (Lx : ℝ) : Measure (ℝ × ℝ × ℝ) := radial.prod (around Lx)

@[fun_prop]
theorem continuous_cyl : Continuous cyl := by
  unfold cyl; fun_prop

instance : IsFiniteMeasure angular := by
  unfold angular; infer_instance

instance (Lx : ℝ) : IsFiniteMeasure (around Lx) := by
  unfold around; infer_instance

instance : IsFiniteMeasure radial := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  have h : IntegrableOn (fun r : ℝ => r) (Icc 0 1) := continuousOn_id.integrableOn_Icc
  exact (h.mono_set Ioo_subset_Icc_self).2

instance (Lx : ℝ) : IsFiniteMeasure (cylMeasure Lx) := by
  unfold cylMeasure; infer_instance

open scoped Classical in
theorem measurePreserving_polar :
    MeasurePreserving (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) (radial.prod angular)
      (volume.restrict {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}) := by
  have hmeas : Measurable (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) := by fun_prop
  refine ⟨hmeas, ?_⟩
  ext s hs
  have hdisc : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply hs]
  have h1 : radial.prod angular =
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π)).withDensity fun p => ENNReal.ofReal p.1 := by
    unfold radial angular
    rw [prod_withDensity_left (by fun_prop), Measure.prod_restrict]
    rfl
  rw [h1, withDensity_apply _ (hmeas hs), ← lintegral_indicator (hmeas hs),
    ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  rw [← lintegral_indicator_one (hs.inter hdisc),
    ← lintegral_comp_polarCoord_symm ((s ∩ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}).indicator 1),
    ← lintegral_indicator polarCoord.open_target.measurableSet]
  refine lintegral_congr fun p => ?_
  have h2 : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
    linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
  have h4 : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} ↔ p.1 ^ 2 < 1 := by
    rw [mem_setOf_eq, h2]
  have h5 : p ∈ polarCoord.target ↔ 0 < p.1 ∧ p.2 ∈ Ioo (-π) π := Iff.rfl
  have h6 : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π ↔ (0 < p.1 ∧ p.1 < 1) ∧ p.2 ∈ Ioo (-π) π := Iff.rfl
  rw [indicator_apply, indicator_apply, indicator_apply, polarCoord_symm_apply, indicator_apply]
  simp only [mem_inter_iff, h4, h5, h6, mem_preimage]
  by_cases h0 : 0 < p.1
  · have h3 : p.1 ^ 2 < 1 ↔ p.1 < 1 := by
      constructor <;> intro h <;> nlinarith
    simp only [h3]
    by_cases k1 : p.1 < 1 <;> by_cases k2 : p.2 ∈ Ioo (-π) π <;>
      by_cases k3 : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∈ s <;> simp [h0, k1, k2, k3]
  · simp [h0]

theorem measurePreserving_cyl (Lx : ℝ) :
    MeasurePreserving cyl (cylMeasure Lx) (Domain.pipe Lx).boxMeasure := by
  have h1 : (Domain.pipe Lx).boxMeasure =
      (volume.restrict (Ioo 0 Lx)).prod (volume.restrict {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}) := by
    rw [Measure.prod_restrict]; rfl
  rw [h1]
  have a1 : MeasurePreserving Prod.swap (radial.prod (around Lx)) ((around Lx).prod radial) :=
    Measure.measurePreserving_swap
  have a2 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) ((around Lx).prod radial)
      ((volume.restrict (Ioo 0 Lx)).prod (angular.prod radial)) :=
    measurePreserving_prodAssoc _ _ _
  have a3 : MeasurePreserving (Prod.map id Prod.swap)
      ((volume.restrict (Ioo 0 Lx)).prod (angular.prod radial))
      ((volume.restrict (Ioo 0 Lx)).prod (radial.prod angular)) :=
    (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have a4 := (MeasurePreserving.id (volume.restrict (Ioo 0 Lx))).prod measurePreserving_polar
  exact a4.comp (a3.comp (a2.comp a1))

end ShearStability.Pipe
