-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Motion
public import ShearStability.Periods.WinForm
public import ShearStability.Concrete.Compactness
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The Poincaré inequality in a window, for smooth fields that vanish near the walls
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C : Domain} {L : ℝ}

theorem continuous_gradientC' {φ : Point → CVec} (hφ : ContDiff ℝ ∞ φ) : Continuous (gradientC φ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ji => ?_)
  have h : ContDiff ℝ 1 fun p => φ p ji.2 := ((contDiff_piLp 2).1 hφ ji.2).of_le (by exact_mod_cast le_top)
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The window lies in a box. -/
theorem Domain.window_subset_box (C : Domain) (L : ℝ) : C.window L ⊆ Ioc (-L) L ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc (-(max L 1)) (max L 1) := by
  intro p hp
  have h1 := abs_lt.1 hp.1
  have hh := hp.2.1
  have hcoord : |p.2.1| < 1 ∧ |p.2.2| < max L 1 := by
    cases C with
    | channel _ _ => exact ⟨hh, (hp.2.2 id).trans_le (le_max_left _ _)⟩
    | infiniteChannel => exact ⟨hh, (hp.2.2 id).trans_le (le_max_left _ _)⟩
    | pipe _ =>
      have h2 : p.2.1 ^ 2 + p.2.2 ^ 2 < 1 := sqrt_lt_one_iff.1 hh
      exact ⟨abs_lt.2 ⟨by nlinarith, by nlinarith⟩, (abs_lt.2 ⟨by nlinarith, by nlinarith⟩ : |p.2.2| < 1).trans_le (le_max_right _ _)⟩
    | infinitePipe =>
      have h2 : p.2.1 ^ 2 + p.2.2 ^ 2 < 1 := sqrt_lt_one_iff.1 hh
      exact ⟨abs_lt.2 ⟨by nlinarith, by nlinarith⟩, (abs_lt.2 ⟨by nlinarith, by nlinarith⟩ : |p.2.2| < 1).trans_le (le_max_right _ _)⟩
  have h2 := abs_lt.1 hcoord.1
  have h3 := abs_lt.1 hcoord.2
  exact ⟨⟨h1.1, h1.2.le⟩, ⟨h2.1, h2.2.le⟩, ⟨h3.1, h3.2.le⟩⟩

open Classical in
/-- In the box minus the window every point is at a wall, up to the lateral ends. -/
theorem Domain.ae_box_diff (C : Domain) (L : ℝ) : ∀ᵐ p : Point, p ∈ Ioc (-L) L ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc (-(if C.IsPipe then 1 else L)) (if C.IsPipe then 1 else L) →
    p ∉ C.window L → 1 ≤ C.height p := by
  have e1 : ∀ᵐ p : Point, p.1 ≠ L := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))).ae
    (Measure.ae_ne volume L)
  have e2 : ∀ᵐ p : Point, p.2.2 ≠ L :=
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).comp
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ))))).ae (Measure.ae_ne volume L)
  filter_upwards [e1, e2] with p h1 h2 hp hout
  by_contra hlt
  push Not at hlt
  refine hout ⟨abs_lt.2 ⟨hp.1.1, lt_of_le_of_ne hp.1.2 h1⟩, hlt, fun hC => ?_⟩
  have h3 := hp.2.2
  rw [if_neg hC] at h3
  exact abs_lt.2 ⟨h3.1, lt_of_le_of_ne h3.2 h2⟩

theorem gradientC_eq_zero_of_wall {φ : Point → CVec} (hz : ∃ ρ < 1, ∀ p, ρ ≤ C.height p → φ p = 0) {p : Point} (hp : 1 ≤ C.height p) :
    φ p = 0 ∧ gradientC φ p = 0 := by
  obtain ⟨ρ, hρ, h⟩ := hz
  refine ⟨h p (hρ.le.trans hp), ?_⟩
  have hev : φ =ᶠ[𝓝 p] fun _ => 0 := by
    have : ∀ᶠ q in 𝓝 p, ρ < C.height q := (isOpen_lt continuous_const C.continuous_height).mem_nhds (hρ.trans_le hp)
    exact this.mono fun q hq => h q hq.le
  ext ji
  have h2 : (fun q => φ q ji.2) =ᶠ[𝓝 p] fun _ => 0 := hev.mono fun q hq => by simp only [hq]; rfl
  change fderiv ℝ (fun q => φ q ji.2) p (axis ji.1) = 0
  rw [h2.fderiv_eq]
  simp

/-- The Poincaré inequality on the window. -/
theorem lintegral_window_sq_le {φ : Point → CVec} (hφ : ContDiff ℝ ∞ φ) (hz : ∃ ρ < 1, ∀ p, ρ ≤ C.height p → φ p = 0) (L : ℝ) :
    ∫⁻ p in C.window L, ‖φ p‖ₑ ^ 2 ≤ 4 * ∫⁻ p in C.window L, ‖gradientC φ p‖ₑ ^ 2 := by
  classical
  set B : Set Point := Ioc (-L) L ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc (-(if C.IsPipe then 1 else L)) (if C.IsPipe then 1 else L) with hB
  have hsub : C.window L ⊆ B := by
    intro p hp
    have h1 := abs_lt.1 hp.1
    have h2 := C.window_subset_box L hp
    refine ⟨⟨h1.1, h1.2.le⟩, h2.2.1, ?_⟩
    by_cases hC : C.IsPipe
    · have hh := hp.2.1
      have h3 : |p.2.2| < 1 := by
        cases C with
        | channel _ _ => exact hC.elim
        | infiniteChannel => exact hC.elim
        | pipe _ =>
          have h2 : p.2.1 ^ 2 + p.2.2 ^ 2 < 1 := sqrt_lt_one_iff.1 hh
          exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
        | infinitePipe =>
          have h2 : p.2.1 ^ 2 + p.2.2 ^ 2 < 1 := sqrt_lt_one_iff.1 hh
          exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
      rw [if_pos hC]
      exact ⟨(abs_lt.1 h3).1, (abs_lt.1 h3).2.le⟩
    · have h3 := abs_lt.1 (hp.2.2 hC)
      rw [if_neg hC]
      exact ⟨h3.1, h3.2.le⟩
  have hcφ : Continuous φ := hφ.continuous
  have hcG := continuous_gradientC' hφ
  have hG : Measurable fun p => ‖φ p‖ₑ ^ 2 := hcφ.enorm.measurable.pow_const 2
  have hW : Measurable fun p => ‖gradientC φ p‖ₑ ^ 2 := hcG.enorm.measurable.pow_const 2
  have hslice : ∫⁻ p in B, ‖φ p‖ₑ ^ 2 ≤ 4 * ∫⁻ p in B, ‖gradientC φ p‖ₑ ^ 2 := by
    refine lintegral_le_of_slices_y hG hW _ _ _ fun x z => ?_
    have hline : ContDiff ℝ 1 fun y : ℝ => φ (x, y, z) := (hφ.of_le (by exact_mod_cast le_top)).comp (by fun_prop)
    have h0 : φ (x, -1, z) = 0 := by
      refine (gradientC_eq_zero_of_wall (C := C) hz ?_).1
      cases C <;> simp [Domain.height, Real.one_le_sqrt]
      all_goals nlinarith [sq_nonneg z]
    refine (lintegral_sq_le_of_eq_zero hline h0).trans ?_
    gcongr with y
    have hd : ∀ i, HasDerivAt (fun y => φ (x, y, z) i) (gradientC φ (x, y, z) (1, i)) y := fun i => by
      have h1 : HasFDerivAt (fun p => φ p i) (fderiv ℝ (fun p => φ p i) (x, y, z)) (x, y, z) :=
        ((((contDiff_piLp 2).1 hφ i).differentiable (by simp)) _).hasFDerivAt
      have h2 : HasDerivAt (fun y : ℝ => ((x, y, z) : Point)) (axis 1) y := by
        have h3 := (hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y z))
        exact h3
      exact h1.comp_hasDerivAt y h2
    have h4 : deriv (fun y => φ (x, y, z)) y = WithLp.toLp 2 fun i => gradientC φ (x, y, z) (1, i) := by
      refine HasDerivAt.deriv ?_
      have h5 : HasDerivAt (fun y => WithLp.ofLp (φ (x, y, z))) (fun i => gradientC φ (x, y, z) (1, i)) y := hasDerivAt_pi.2 hd
      exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℂ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y h5
    rw [h4, enorm_le_iff_norm_le, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun j => ∑ i, ‖gradientC φ (x, y, z) (j, i)‖ ^ 2) (fun j _ => Finset.sum_nonneg fun i _ => by positivity) (Finset.mem_univ 1)
  calc ∫⁻ p in C.window L, ‖φ p‖ₑ ^ 2 ≤ ∫⁻ p in B, ‖φ p‖ₑ ^ 2 := lintegral_mono_set hsub
    _ ≤ 4 * ∫⁻ p in B, ‖gradientC φ p‖ₑ ^ 2 := hslice
    _ ≤ 4 * ∫⁻ p in C.window L, ‖gradientC φ p‖ₑ ^ 2 := by
        refine mul_le_mul' le_rfl (setLIntegral_le_of_ae_eq_zero hW ?_)
        filter_upwards [C.ae_box_diff L] with p hp h1 h2
        simp [(gradientC_eq_zero_of_wall (C := C) hz (hp h1 h2)).2]

end ShearStability
