-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Neutral
public import ShearStability.Mode.Wall
public import ShearStability.Mode.Continuation
public import ShearStability.Concrete.Channel.Equations

/-!
# No critical field of the channel is a neutral wave (Theorem 2, channel)
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Channel

open scoped ComplexConjugate

variable {Lx Lz a b q ν θ : ℝ} {U dU : ℝ → ℝ}

/-- The gradient mode of the complex field `w₁ + i w₂`. -/
noncomputable def pairGrad (a b : ℝ) (w₁ w₂ : Pair (.channel Lx Lz)) (y : ℝ) (i : Fin 3) : ℂ :=
  gradMode a b w₁ 1 y i + Complex.I * gradMode a b w₂ 1 y i

/-- The continuous representative of the mode of the complex field `w₁ + i w₂`. -/
noncomputable def pairMode (a b : ℝ) (w₁ w₂ : Pair (.channel Lx Lz)) (y : ℝ) (i : Fin 3) : ℂ :=
  -∫ t in y..1, pairGrad a b w₁ w₂ t i

theorem pairMode_ae (hfit : Fits Lx Lz a b) {w₁ w₂ : Pair (.channel Lx Lz)} (h₁ : w₁ ∈ spaceV (.channel Lx Lz))
    (h₂ : w₂ ∈ spaceV (.channel Lx Lz)) : ∀ᵐ y ∂lineMeasure, ∀ i,
      pairMode a b w₁ w₂ y i = fieldMode a b w₁ y i + Complex.I * fieldMode a b w₂ y i := by
  filter_upwards [ae_all_iff.2 fun i => (gradMode_one hfit h₁ i).2, ae_all_iff.2 fun i => (gradMode_one hfit h₂ i).2,
    ae_restrict_mem measurableSet_Ioo] with y e₁ e₂ hy i
  have hi : ∀ w : Pair (.channel Lx Lz), IntervalIntegrable (fun t => gradMode a b w 1 t i) volume y 1 := fun w =>
    intervalIntegrable_of_line (integrable_gradMode a b w 1 i) (Ioo_subset_Icc_self hy) (by simp)
  simp only [pairMode, pairGrad]
  rw [intervalIntegral.integral_add (hi w₁) ((hi w₂).const_mul _), intervalIntegral.integral_const_mul, e₁, e₂]
  ring

theorem isNeutralMode (hfit : Fits Lx Lz a b) (hν : ν ≠ 0) (hU : ContinuousOn U (Icc (-1) 1))
    (hcd : ContinuousOn dU (Icc (-1) 1)) (hdU : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt U (dU y) (Icc (-1) 1) y)
    {w₁ w₂ : Pair (.channel Lx Lz)} (h : (flow Lx Lz U q).IsNeutral ν θ w₁ w₂) :
    IsNeutralMode a b θ ν q U dU (pairMode a b w₁ w₂) (pairGrad a b w₁ w₂) where
  integrable i := (intervalIntegrable_of_line (integrable_gradMode a b w₁ 1 i) (by simp) (by simp)).add
    ((intervalIntegrable_of_line (integrable_gradMode a b w₂ 1 i) (by simp) (by simp)).const_mul _)
  eq_integral y _ i := rfl
  total i := by
    have hi : ∀ w : Pair (.channel Lx Lz), IntervalIntegrable (fun t => gradMode a b w 1 t i) volume (-1) 1 := fun w =>
      intervalIntegrable_of_line (integrable_gradMode a b w 1 i) (by simp) (by simp)
    simp only [pairGrad]
    rw [intervalIntegral.integral_add (hi w₁) ((hi w₂).const_mul _), intervalIntegral.integral_const_mul,
      (gradMode_one hfit h.mem₁ i).1, (gradMode_one hfit h.mem₂ i).1]
    simp
  divergence_eq_zero := by
    filter_upwards [pairMode_ae hfit h.mem₁ h.mem₂, gradMode_trace (a := a) (b := b) h.mem₁,
      gradMode_trace (a := a) (b := b) h.mem₂, gradMode_zero hfit h.mem₁ 0, gradMode_zero hfit h.mem₂ 0,
      gradMode_two hfit h.mem₁ 2, gradMode_two hfit h.mem₂ 2] with y hy t₁ t₂ z₁ z₂ s₁ s₂
    rw [Fin.sum_univ_three] at t₁ t₂
    rw [hy, hy, pairGrad]
    rw [z₁, s₁] at t₁
    rw [z₂, s₂] at t₂
    linear_combination t₁ + Complex.I * t₂
  skew φ hφ := by
    obtain ⟨i₁, e₁⟩ := skew_mode (θ := -θ) hfit hU hcd hdU h.mem₁ h.skew₁ hφ
    obtain ⟨i₂, e₂⟩ := skew_mode (θ := θ) hfit hU hcd hdU h.mem₂ h.skew₂ hφ
    have m₁ := integrable_massDensity hfit hφ w₁
    have m₂ := integrable_massDensity hfit hφ w₂
    have hsplit : ∫ y, (Complex.I * θ * (massDensity (fieldMode a b w₁) φ y + Complex.I * massDensity (fieldMode a b w₂) φ y)
        - (skewDensity a q U dU (fieldMode a b w₁) φ y + Complex.I * skewDensity a q U dU (fieldMode a b w₂) φ y))
          ∂lineMeasure = 0 := by
      have k₁ : Integrable (fun y => Complex.I * θ * (massDensity (fieldMode a b w₁) φ y
          + Complex.I * massDensity (fieldMode a b w₂) φ y)) lineMeasure := (m₁.add (m₂.const_mul _)).const_mul _
      have k₂ : Integrable (fun y => skewDensity a q U dU (fieldMode a b w₁) φ y
          + Complex.I * skewDensity a q U dU (fieldMode a b w₂) φ y) lineMeasure := i₁.add (i₂.const_mul _)
      rw [integral_sub k₁ k₂, integral_const_mul,
        integral_add m₁ (m₂.const_mul _), integral_add i₁ (i₂.const_mul _), integral_const_mul, integral_const_mul, e₁, e₂]
      push_cast
      linear_combination (θ * ∫ y, massDensity (fieldMode a b w₂) φ y ∂lineMeasure) * Complex.I_sq
    rw [← integral_line_eq, ← hsplit]
    refine integral_congr_ae ?_
    filter_upwards [pairMode_ae hfit h.mem₁ h.mem₂] with y hy
    simp only [hy, massDensity, skewDensity, Fin.sum_univ_three]
    ring
  critical φ hφ := by
    obtain ⟨i₁, e₁⟩ := critical_mode (q := q) hfit hcd hdU h.mem₁ h.critical₁ hφ
    obtain ⟨i₂, e₂⟩ := critical_mode (q := q) hfit hcd hdU h.mem₂ h.critical₂ hφ
    have hsplit : ∫ y, (ν : ℂ)⁻¹ * (criticalDensity a b ν dU (fieldMode a b w₁) (gradMode a b w₁ 1) φ y
        + Complex.I * criticalDensity a b ν dU (fieldMode a b w₂) (gradMode a b w₂ 1) φ y) ∂lineMeasure = 0 := by
      rw [integral_const_mul, integral_add i₁ (i₂.const_mul _), integral_const_mul, e₁, e₂]
      simp
    rw [← integral_line_eq, ← hsplit]
    refine integral_congr_ae ?_
    have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
    filter_upwards [pairMode_ae hfit h.mem₁ h.mem₂] with y hy
    simp only [hy, pairGrad, criticalDensity, Fin.sum_univ_three]
    field_simp
    ring

/-- The modes of a neutral critical field vanish. -/
theorem fieldMode_eq_zero (hfit : Fits Lx Lz a b) (hν : ν ≠ 0) (hU : ContDiffOn ℝ ∞ U (Icc (-1) 1))
    (hwall : derivWithin U (Icc (-1) 1) (-1) ≠ 0 ∨ derivWithin U (Icc (-1) 1) 1 ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0)
    (htilt : a ≠ 0 ∨ ∃ y ∈ Ioo (-1 : ℝ) 1, deriv U y / 2 - q ≠ 0)
    {w₁ w₂ : Pair (.channel Lx Lz)} (h : (flow Lx Lz U q).IsNeutral ν θ w₁ w₂) :
    ∀ᵐ y ∂lineMeasure, ∀ i, fieldMode a b w₁ y i + Complex.I * fieldMode a b w₂ y i = 0 := by
  have hdU : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt U (derivWithin U (Icc (-1) 1) y) (Icc (-1) 1) y := fun y hy =>
    ((hU.differentiableOn (by simp)) y hy).hasDerivWithinAt
  have hcd : ContinuousOn (derivWithin U (Icc (-1) 1)) (Icc (-1) 1) :=
    hU.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)
  have hzero := (isNeutralMode hfit hν hU.continuousOn hcd hdU h).eq_zero hU hdU hwall hab
    (htilt.imp_right fun ⟨y, hy, hne⟩ => ⟨y, hy, by rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]⟩)
  filter_upwards [pairMode_ae hfit h.mem₁ h.mem₂, ae_restrict_mem measurableSet_Ioo] with y hy hmem i
  rw [← hy i, hzero y hmem]
  rfl

/-- A pair of real functions whose modes `u₁ + i u₂` all vanish is zero. -/
theorem pair_eq_zero_of_modes (hLx : 0 < Lx) (hLz : 0 < Lz) {u₁ u₂ : Point → ℝ}
    (h₁ : Integrable u₁ (Domain.channel Lx Lz).boxMeasure) (h₂ : Integrable u₂ (Domain.channel Lx Lz).boxMeasure)
    (h : ∀ m n : ℤ, ∀ᵐ y ∂lineMeasure, mode Lx Lz (2 * Real.pi * m / Lx) (2 * Real.pi * n / Lz) (fun p => (u₁ p : ℂ)) y
      + Complex.I * mode Lx Lz (2 * Real.pi * m / Lx) (2 * Real.pi * n / Lz) (fun p => (u₂ p : ℂ)) y = 0) :
    ∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, u₁ p = 0 ∧ u₂ p = 0 := by
  have hc₁ : Integrable (fun p => (u₁ p : ℂ)) (Domain.channel Lx Lz).boxMeasure := h₁.ofReal
  have hc₂ : Integrable (fun p => Complex.I * (u₂ p : ℂ)) (Domain.channel Lx Lz).boxMeasure := h₂.ofReal.const_mul _
  have hall := ae_eq_zero_of_modes hLx hLz (hc₁.add hc₂) fun m n => by
    filter_upwards [h m n, mode_add (a := 2 * Real.pi * m / Lx) (b := 2 * Real.pi * n / Lz) hc₁ hc₂] with y hy hadd
    rw [mode_const_mul] at hadd
    exact hadd.trans hy
  filter_upwards [hall] with p hp
  have hre := congrArg Complex.re hp
  have him := congrArg Complex.im hp
  simp at hre him
  exact ⟨hre, him⟩

theorem streamwise (hLx : 0 < Lx) (hLz : 0 < Lz) (hν : ν ≠ 0) (hU : ContDiffOn ℝ ∞ U (Icc (-1) 1))
    (hwall : derivWithin U (Icc (-1) 1) (-1) ≠ 0 ∨ derivWithin U (Icc (-1) 1) 1 ≠ 0)
    {w₁ w₂ : Pair (.channel Lx Lz)} (h : (flow Lx Lz U q).IsNeutral ν θ w₁ w₂) :
    ∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, ∀ i, w₁.snd p (0, i) = 0 ∧ w₂.snd p (0, i) = 0 := by
  refine ae_all_iff.2 fun i => pair_eq_zero_of_modes hLx hLz (integrable_snd w₁ (0, i)) (integrable_snd w₂ (0, i)) fun m n => ?_
  have hfit := fits hLx hLz m n
  have hstep : ∀ᵐ y ∂lineMeasure, ((2 * Real.pi * m / Lx : ℝ) : ℂ) *
      (fieldMode (2 * Real.pi * m / Lx) (2 * Real.pi * n / Lz) w₁ y i
        + Complex.I * fieldMode (2 * Real.pi * m / Lx) (2 * Real.pi * n / Lz) w₂ y i) = 0 := by
    by_cases ha : 2 * Real.pi * m / Lx = 0
    · exact ae_of_all _ fun y => by rw [ha]; simp
    · filter_upwards [fieldMode_eq_zero hfit hν hU hwall (.inl ha) (.inl ha) h] with y hy
      rw [hy i, mul_zero]
  filter_upwards [hstep, gradMode_zero hfit h.mem₁ i, gradMode_zero hfit h.mem₂ i] with y hy e₁ e₂
  simp only [gradMode] at e₁ e₂
  rw [e₁, e₂]
  linear_combination Complex.I * hy

/-- The component normal to the walls vanishes. -/
theorem normal_eq_zero (hLx : 0 < Lx) (hLz : 0 < Lz) (hν : ν ≠ 0) (hU : ContDiffOn ℝ ∞ U (Icc (-1) 1))
    (hwall : derivWithin U (Icc (-1) 1) (-1) ≠ 0 ∨ derivWithin U (Icc (-1) 1) 1 ≠ 0)
    (htilt : ∃ y ∈ Ioo (-1 : ℝ) 1, deriv U y / 2 - q ≠ 0)
    {w₁ w₂ : Pair (.channel Lx Lz)} (h : (flow Lx Lz U q).IsNeutral ν θ w₁ w₂) :
    ∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, w₁.fst p 1 = 0 ∧ w₂.fst p 1 = 0 := by
  refine pair_eq_zero_of_modes hLx hLz (integrable_fst w₁ 1) (integrable_fst w₂ 1) fun m n => ?_
  have hfit := fits hLx hLz m n
  by_cases hab : 2 * Real.pi * m / Lx ≠ 0 ∨ 2 * Real.pi * n / Lz ≠ 0
  · filter_upwards [fieldMode_eq_zero hfit hν hU hwall hab (.inr htilt) h] with y hy
    exact hy 1
  · rw [not_or, not_not, not_not] at hab
    rw [hab.1, hab.2] at hfit ⊢
    have hone : ∀ {w : Pair (.channel Lx Lz)}, w ∈ spaceV (.channel Lx Lz) → ∀ᵐ y ∂lineMeasure, fieldMode 0 0 w y 1 = 0 :=
      fun {w} hw => by
        have hg : ∀ᵐ y ∂lineMeasure, gradMode 0 0 w 1 y 1 = 0 := by
          filter_upwards [gradMode_trace (a := 0) (b := 0) hw, gradMode_zero hfit hw 0, gradMode_two hfit hw 2] with y t z s
          rw [Fin.sum_univ_three, z, s] at t
          simpa using t
        filter_upwards [(gradMode_one hfit hw 1).2, ae_restrict_mem measurableSet_Ioo] with y hy hmem
        rw [hy, neg_eq_zero, intervalIntegral.integral_of_le hmem.2.le, integral_Ioc_eq_integral_Ioo]
        refine (integral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
        exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hmem.1.le) hg
    filter_upwards [hone h.mem₁, hone h.mem₂] with y e₁ e₂
    simp only [fieldMode] at e₁ e₂
    rw [e₁, e₂]
    simp

/-- A critical field without a normal component is zero. -/
theorem eq_zero_of_normal (hLx : 0 < Lx) (hLz : 0 < Lz) (hν : ν ≠ 0)
    (hdU : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt U (dU y) (Icc (-1) 1) y)
    {w : Pair (.channel Lx Lz)} (hw : w ∈ spaceV (.channel Lx Lz))
    (hcrit : ν * inner ℝ w.snd w.snd + (flow Lx Lz U q).productionPolar w.fst w.fst = 0)
    (hnormal : ∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, w.fst p 1 = 0) : w = 0 := by
  have hprod : (flow Lx Lz U q).productionPolar w.fst w.fst = 0 := by
    refine (integral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
    filter_upwards [hnormal, ae_box_mem Lx Lz] with p hp hy
    rw [sum_partialD_base hdU hy, hp]
    simp
  have hsnd : w.snd = 0 := by
    rw [hprod, add_zero, mul_eq_zero, inner_self_eq_zero] at hcrit
    exact hcrit.resolve_left hν
  have hgrad : ∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, w.snd p = 0 := by
    rw [hsnd]
    exact Lp.coeFn_zero _ _ _
  have hfst : ∀ i, ∀ᵐ p ∂(Domain.channel Lx Lz).boxMeasure, w.fst p i = 0 ∧ (fun _ => (0 : ℝ)) p = 0 := fun i =>
    pair_eq_zero_of_modes hLx hLz (integrable_fst w i) (integrable_zero _ _ _) fun m n => by
      have hfit := fits hLx hLz m n
      have hg : ∀ᵐ y ∂lineMeasure, gradMode (2 * Real.pi * m / Lx) (2 * Real.pi * n / Lz) w 1 y i = 0 := by
        have hz : (fun p => (w.snd p (1, i) : ℂ)) =ᵐ[(Domain.channel Lx Lz).boxMeasure] fun _ => 0 := by
          filter_upwards [hgrad] with p hp
          simp [hp]
        filter_upwards [mode_congr (a := 2 * Real.pi * m / Lx) (b := 2 * Real.pi * n / Lz) hz] with y hy
        rw [gradMode, hy]
        simp [mode]
      filter_upwards [(gradMode_one hfit hw i).2, ae_restrict_mem measurableSet_Ioo] with y hy hmem
      simp only [fieldMode] at hy
      rw [hy, intervalIntegral.integral_of_le hmem.2.le, integral_Ioc_eq_integral_Ioo,
        integral_congr_ae (g := fun _ => 0) (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hmem.1.le) hg)]
      simp [mode]
  have hfst' : w.fst = 0 := by
    refine Lp.ext ?_
    filter_upwards [ae_all_iff.2 hfst, Lp.coeFn_zero Vec 2 (Domain.channel Lx Lz).boxMeasure] with p hp h0
    rw [h0]
    ext i
    exact (hp i).1
  exact (WithLp.ofLp_injective 2) (Prod.ext hfst' hsnd)

end Channel

/-- A neutral critical field does not depend on `x`, if the slope of the profile is not zero at a wall. -/
theorem channel_neutral_streamwise (F : ShearFlow) (hF : F.Admissible) (Lx Lz : ℝ) (hdom : F.domain = .channel Lx Lz)
    (hwall : F.ShearAtWall) {ν θ : ℝ} (hν : 0 < ν) {w₁ w₂ : Pair F.domain} (h : F.IsNeutral ν θ w₁ w₂) :
    F.StreamwiseIndependent w₁ ∧ F.StreamwiseIndependent w₂ := by
  obtain ⟨D, U, q⟩ := F
  simp only at hdom
  subst hdom
  have hall := Channel.streamwise hF.periods.1 hF.periods.2 hν.ne' (hF.smooth_channel id)
    (hwall.elim (fun h => h.2) fun h => h.1.elim) h
  exact ⟨hall.mono fun p hp i => (hp i).1, hall.mono fun p hp i => (hp i).2⟩

/-- If moreover `U'/2 - q` is not identically zero, the field is zero. -/
theorem channel_neutral_eq_zero (F : ShearFlow) (hF : F.Admissible) (Lx Lz : ℝ) (hdom : F.domain = .channel Lx Lz)
    (hwall : F.ShearAtWall) (htilt : F.TiltNonzero) {ν θ : ℝ} (hν : 0 < ν) {w₁ w₂ : Pair F.domain}
    (h : F.IsNeutral ν θ w₁ w₂) : w₁ = 0 ∧ w₂ = 0 := by
  obtain ⟨D, U, q⟩ := F
  simp only at hdom
  subst hdom
  have hU : ContDiffOn ℝ ∞ U (Icc (-1) 1) := hF.smooth_channel id
  have hdU : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt U (derivWithin U (Icc (-1) 1) y) (Icc (-1) 1) y := fun y hy =>
    ((hU.differentiableOn (by simp)) y hy).hasDerivWithinAt
  have hnormal := Channel.normal_eq_zero hF.periods.1 hF.periods.2 hν.ne' hU
    (hwall.elim (fun h => h.2) fun h => h.1.elim) (htilt.elim (fun h => h.2) fun h => h.1.elim) h
  exact ⟨Channel.eq_zero_of_normal (q := q) hF.periods.1 hF.periods.2 hν.ne' hdU h.mem₁ (h.critical₁ _ h.mem₁)
      (hnormal.mono fun p hp => hp.1),
    Channel.eq_zero_of_normal (q := q) hF.periods.1 hF.periods.2 hν.ne' hdU h.mem₂ (h.critical₂ _ h.mem₂)
      (hnormal.mono fun p hp => hp.2)⟩

end ShearStability
