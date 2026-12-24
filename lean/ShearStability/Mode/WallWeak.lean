-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Tactic

/-!
# Weak derivatives of continuous functions on an interval

The fundamental lemma and the lemma of du Bois-Reymond for real test functions with compact support in `(α, β)`.
-/

@[expose] public section

namespace ShearStability.Mode

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- Smooth real functions with compact support in `(α, β)`. -/
structure IsWallBump (α β : ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  subset : tsupport χ ⊆ Ioo α β

namespace IsWallBump

variable {α β : ℝ} {χ : ℝ → ℝ}

theorem deriv (hχ : IsWallBump α β χ) : IsWallBump α β (deriv χ) where
  smooth := (contDiff_infty_iff_deriv.1 hχ.smooth).2
  compact := hχ.compact.deriv
  subset := tsupport_deriv_subset.trans hχ.subset

theorem eq_zero (hχ : IsWallBump α β χ) {y : ℝ} (hy : y ∉ Ioo α β) : χ y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hy (hχ.subset h)

theorem hasDerivAt (hχ : IsWallBump α β χ) (y : ℝ) : HasDerivAt χ (_root_.deriv χ y) y :=
  ((contDiff_infty_iff_deriv.1 hχ.smooth).1 y).hasDerivAt

theorem hasDerivAt_ofReal (hχ : IsWallBump α β χ) (y : ℝ) :
    HasDerivAt (fun t => (χ t : ℂ)) (_root_.deriv χ y : ℝ) y := (hχ.hasDerivAt y).ofReal_comp

theorem eventually_eq_zero (hχ : IsWallBump α β χ) {y : ℝ} (hy : y ∉ Ioo α β) : ∀ᶠ t in 𝓝 y, χ t = 0 :=
  notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hχ.subset h)

/-- The support lies in a closed interval inside `(α, β)`. -/
theorem exists_Icc (h : α < β) (hχ : IsWallBump α β χ) :
    ∃ y₁ y₂, α < y₁ ∧ y₁ < y₂ ∧ y₂ < β ∧ ∀ y, y ∉ Icc y₁ y₂ → χ y = 0 := by
  rcases (tsupport χ).eq_empty_or_nonempty with he | hne
  · refine ⟨(2 * α + β) / 3, (α + 2 * β) / 3, by linarith, by linarith, by linarith, fun y _ => ?_⟩
    exact image_eq_zero_of_notMem_tsupport (by simp [he])
  · have hK : IsCompact (tsupport χ) := hχ.compact
    have h1 := hχ.subset (hK.sInf_mem hne)
    have h2 := hχ.subset (hK.sSup_mem hne)
    have h12 : sInf (tsupport χ) ≤ sSup (tsupport χ) := csInf_le_csSup hne hK.bddBelow hK.bddAbove
    refine ⟨(α + sInf (tsupport χ)) / 2, (sSup (tsupport χ) + β) / 2, by linarith [h1.1], by linarith [h1.1, h2.2],
      by linarith [h2.2], fun y hy => image_eq_zero_of_notMem_tsupport fun hmem => hy ⟨?_, ?_⟩⟩
    · linarith [csInf_le hK.bddBelow hmem, h1.1]
    · linarith [le_csSup hK.bddAbove hmem, h2.2]

/-- A smooth function on an open set that contains `(α, β)`, times a test function, is smooth. -/
theorem contDiff_mul (hχ : IsWallBump α β χ) {s : Set ℝ} (hs : IsOpen s) (hsub : Ioo α β ⊆ s) {h : ℝ → ℂ}
    (hh : ContDiffOn ℝ ∞ h s) : ContDiff ℝ ∞ fun y => h y * χ y := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ioo α β
  · exact (hh.contDiffAt (hs.mem_nhds (hsub hy))).mul ((Complex.ofRealCLM.contDiff.comp hχ.smooth).contDiffAt)
  · have : (fun y => h y * χ y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hχ.eventually_eq_zero hy] with t ht
      simp [ht]
    exact contDiffAt_const.congr_of_eventuallyEq this

theorem continuous_mul (hχ : IsWallBump α β χ) {h : ℝ → ℂ} (hh : ContinuousOn h (Ioo α β)) :
    Continuous fun y => h y * χ y := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Ioo α β
  · exact (hh.continuousAt (isOpen_Ioo.mem_nhds hy)).mul
      (Complex.continuous_ofReal.comp hχ.smooth.continuous).continuousAt
  · have : (fun y => h y * χ y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hχ.eventually_eq_zero hy] with t ht
      simp [ht]
    exact continuousAt_const.congr this.symm

theorem hasCompactSupport_mul (hχ : IsWallBump α β χ) (h : ℝ → ℂ) : HasCompactSupport fun y => h y * χ y := by
  refine hχ.compact.mono fun y hy => ?_
  rw [Function.mem_support] at hy ⊢
  intro h0
  exact hy (by rw [h0, Complex.ofReal_zero, mul_zero])

theorem integrable_mul (hχ : IsWallBump α β χ) {h : ℝ → ℂ} (hh : ContinuousOn h (Ioo α β)) :
    Integrable (fun y => h y * χ y) volume :=
  (hχ.continuous_mul hh).integrable_of_hasCompactSupport (hχ.hasCompactSupport_mul h)

theorem integral_eq (hχ : IsWallBump α β χ) (h : ℝ → ℂ) : ∫ y in α..β, h y * χ y = ∫ y, h y * χ y := by
  refine intervalIntegral.integral_eq_integral_of_support_subset fun y hy => ?_
  by_contra hy'
  exact hy (by simp [hχ.eq_zero fun h => hy' (Ioo_subset_Ioc_self h)])

theorem sub_const_mul {η χ₀ : ℝ → ℝ} (hη : IsWallBump α β η) (h₀ : IsWallBump α β χ₀) (k : ℝ) :
    IsWallBump α β fun y => η y - k * χ₀ y where
  smooth := hη.smooth.sub (contDiff_const.mul h₀.smooth)
  compact := hη.compact.sub (h₀.compact.mul_left (f := fun _ => k))
  subset := by
    refine (tsupport_sub η (fun y => k * χ₀ y)).trans (union_subset hη.subset ?_)
    exact (tsupport_mul_subset_right (f := fun _ => k)).trans h₀.subset

/-- There is a test function with integral one. -/
theorem exists_integral_eq_one (h : α < β) : ∃ χ₀, IsWallBump α β χ₀ ∧ ∫ y, χ₀ y = 1 := by
  let b : ContDiffBump ((α + β) / 2) := ⟨(β - α) / 8, (β - α) / 4, by linarith, by linarith⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed, ?_⟩, b.integral_normed⟩
  rw [b.tsupport_normed_eq, Real.closedBall_eq_Icc]
  intro y hy
  have h1 : (α + β) / 2 - (β - α) / 4 ≤ y := hy.1
  have h2 : y ≤ (α + β) / 2 + (β - α) / 4 := hy.2
  exact ⟨by linarith, by linarith⟩

/-- A test function with integral zero is the derivative of a test function. -/
theorem exists_antideriv (h : α < β) (hχ : IsWallBump α β χ) (h0 : ∫ y, χ y = 0) :
    ∃ ζ, IsWallBump α β ζ ∧ ∀ y, _root_.deriv ζ y = χ y := by
  obtain ⟨y₁, y₂, h1, h12, h2, hout⟩ := hχ.exists_Icc h
  have hder : ∀ y, HasDerivAt (fun y => ∫ t in α..y, χ t) (χ y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hχ.smooth.continuous.intervalIntegrable _ _)
      hχ.smooth.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hχ.smooth.continuous.continuousAt
  have hsupp : tsupport (fun y => ∫ t in α..y, χ t) ⊆ Icc y₁ y₂ := by
    refine closure_minimal (fun y hy => ?_) isClosed_Icc
    by_contra hy'
    apply hy
    rcases lt_or_ge y y₁ with hlt | hge
    · change ∫ t in α..y, χ t = 0
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro t ht
      refine hout t fun ht' => ?_
      have : t ≤ max α y := ht.2
      exact absurd (ht'.1.trans this) (not_le.2 (max_lt h1 hlt))
    · have hgt : y₂ < y := not_le.1 fun hle => hy' ⟨hge, hle⟩
      change ∫ t in α..y, χ t = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset, h0]
      intro t ht
      have ht' : t ∈ Icc y₁ y₂ := by
        by_contra hn
        exact ht (hout t hn)
      exact ⟨h1.trans_le ht'.1, ht'.2.trans hgt.le⟩
  refine ⟨fun y => ∫ t in α..y, χ t, ⟨?_, ?_, ?_⟩, fun y => (hder y).deriv⟩
  · refine contDiff_infty_iff_deriv.2 ⟨fun y => (hder y).differentiableAt, ?_⟩
    rw [show _root_.deriv (fun y => ∫ t in α..y, χ t) = χ from funext fun y => (hder y).deriv]
    exact hχ.smooth
  · exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsupp
  · exact hsupp.trans fun y hy => ⟨h1.trans_le hy.1, hy.2.trans_lt h2⟩

end IsWallBump

variable {α β : ℝ}

/-- The fundamental lemma for continuous functions. -/
theorem eq_zero_of_integral_bump {F : ℝ → ℂ} (hF : ContinuousOn F (Ioo α β))
    (h : ∀ χ, IsWallBump α β χ → ∫ y in α..β, F y * χ y = 0) : ∀ y ∈ Ioo α β, F y = 0 := by
  have hae : ∀ᵐ y ∂volume, y ∈ Ioo α β → F y = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hF.locallyIntegrableOn measurableSet_Ioo)
      fun χ h1 h2 h3 => ?_
    have hχ : IsWallBump α β χ := ⟨h1, h2, h3⟩
    rw [← h χ hχ, hχ.integral_eq]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [mul_comm]
  have hae' : F =ᵐ[volume.restrict (Ioo α β)] fun _ => 0 := (ae_restrict_iff' measurableSet_Ioo).2 hae
  exact fun y hy => Measure.eqOn_open_of_ae_eq hae' isOpen_Ioo hF continuousOn_const hy

/-- Integration by parts against a test function. -/
theorem integral_by_parts_bump {H G : ℝ → ℂ} (hG : ContinuousOn G (Ioo α β))
    (hH : ∀ y ∈ Ioo α β, HasDerivAt H (G y) y) {χ : ℝ → ℝ} (hχ : IsWallBump α β χ) :
    (∫ y, H y * (deriv χ y : ℝ)) + ∫ y, G y * χ y = 0 := by
  have hHc : ContinuousOn H (Ioo α β) := fun y hy => (hH y hy).continuousAt.continuousWithinAt
  have i1 := hχ.deriv.integrable_mul hHc
  have i2 := hχ.integrable_mul hG
  rw [← integral_add i1 i2]
  refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun y => H y * χ y) (fun y => ?_) (i1.add i2)
    (hχ.integrable_mul hHc)
  by_cases hy : y ∈ Ioo α β
  · refine ((hH y hy).mul (hχ.hasDerivAt_ofReal y)).congr_deriv ?_
    ring
  · have h0 : (fun y => H y * χ y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hχ.eventually_eq_zero hy] with t ht
      simp [ht]
    rw [hχ.eq_zero hy, hχ.deriv.eq_zero hy]
    simpa using (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq h0

/-- The lemma of du Bois-Reymond. -/
theorem exists_eq_const_of_integral_deriv {Q : ℝ → ℂ} (hαβ : α < β) (hQ : ContinuousOn Q (Ioo α β))
    (h : ∀ χ, IsWallBump α β χ → ∫ y, Q y * (deriv χ y : ℝ) = 0) : ∃ K, ∀ y ∈ Ioo α β, Q y = K := by
  obtain ⟨χ₀, h₀, hone⟩ := IsWallBump.exists_integral_eq_one hαβ
  refine ⟨∫ y, Q y * χ₀ y, fun y hy => sub_eq_zero.1 ?_⟩
  refine eq_zero_of_integral_bump (F := fun y => Q y - ∫ t, Q t * χ₀ t) (hQ.sub continuousOn_const)
    (fun η hη => ?_) y hy
  have hηint : Integrable η volume := hη.smooth.continuous.integrable_of_hasCompactSupport hη.compact
  have h₀int : Integrable χ₀ volume := h₀.smooth.continuous.integrable_of_hasCompactSupport h₀.compact
  have hz : ∫ t, (η t - (∫ r, η r) * χ₀ t) = 0 := by
    rw [integral_sub hηint (h₀int.const_mul _), integral_const_mul, hone, mul_one, sub_self]
  obtain ⟨ζ, hζ, hζ'⟩ := (hη.sub_const_mul h₀ (∫ r, η r)).exists_antideriv hαβ hz
  have hzero := h ζ hζ
  have e1 : ∀ t, Q t * (deriv ζ t : ℝ) = Q t * η t - ((∫ r, η r : ℝ) : ℂ) * (Q t * χ₀ t) := fun t => by
    rw [hζ']
    push_cast
    ring
  simp only [e1] at hzero
  rw [integral_sub (hη.integrable_mul hQ) ((h₀.integrable_mul hQ).const_mul _), integral_const_mul] at hzero
  rw [hη.integral_eq]
  have e2 : ∀ t, (Q t - ∫ t, Q t * χ₀ t) * η t = Q t * η t - (∫ t, Q t * χ₀ t) * η t := fun t => sub_mul _ _ _
  simp only [e2]
  have hηC : Integrable (fun t => (η t : ℂ)) volume := hηint.ofReal
  rw [integral_sub (hη.integrable_mul hQ) (hηC.const_mul _), integral_const_mul, integral_complex_ofReal, ← hzero]
  ring

/-- The antiderivative of a continuous function on `(α, β]` that vanishes at `β`. -/
theorem hasDerivAt_primitive {G : ℝ → ℂ} (hG : ContinuousOn G (Ioc α β)) {y : ℝ} (hy : y ∈ Ioo α β) :
    HasDerivAt (fun y => ∫ t in β..y, G t) (G y) y := by
  have hc : ContinuousOn G (Ioo α β) := hG.mono Ioo_subset_Ioc_self
  refine intervalIntegral.integral_hasDerivAt_right ?_ (hc.stronglyMeasurableAtFilter isOpen_Ioo y hy)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hy))
  refine ContinuousOn.intervalIntegrable (hG.mono ?_)
  rw [uIcc_of_ge hy.2.le]
  exact fun t ht => ⟨hy.1.trans_le ht.1, ht.2⟩

theorem exists_bound_primitive {G : ℝ → ℂ} (hαβ : α < β) (hG : ContinuousOn G (Ioc α β)) :
    ∃ C, ∀ᶠ y in 𝓝[<] β, ‖∫ t in β..y, G t‖ ≤ C * (β - y) := by
  have hm : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (α + β) / 2) (b := β)).exists_bound_of_continuousOn
    (hG.mono fun t ht => ⟨hm.1.trans_le ht.1, ht.2⟩)
  refine ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hm.2] with y hy
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := β) (b := y) (C := C) (f := G) fun t ht => by
    rw [uIoc_of_ge hy.2.le] at ht
    exact hC t ⟨hy.1.le.trans ht.1.le, ht.2⟩
  rwa [abs_of_neg (sub_neg.2 hy.2), neg_sub] at this

/-- A continuous function on `(α, β]` with a continuous weak derivative, zero at `β`. -/
theorem eq_primitive_of_weak {P G : ℝ → ℂ} (hαβ : α < β) (hP : ContinuousOn P (Ioc α β))
    (hG : ContinuousOn G (Ioc α β)) (hPβ : P β = 0)
    (h : ∀ χ, IsWallBump α β χ → ∫ y in α..β, (P y * (deriv χ y : ℝ) + G y * χ y) = 0) :
    ∀ y ∈ Ioc α β, P y = ∫ t in β..y, G t := by
  have hP' : ContinuousOn P (Ioo α β) := hP.mono Ioo_subset_Ioc_self
  have hG' : ContinuousOn G (Ioo α β) := hG.mono Ioo_subset_Ioc_self
  have hH := fun y (hy : y ∈ Ioo α β) => hasDerivAt_primitive hG hy
  have hHc : ContinuousOn (fun y => ∫ t in β..y, G t) (Ioo α β) :=
    fun y hy => (hH y hy).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := exists_eq_const_of_integral_deriv (Q := fun y => P y - ∫ t in β..y, G t) hαβ (hP'.sub hHc)
    fun χ hχ => by
      have h1 := h χ hχ
      rw [intervalIntegral.integral_add (hχ.deriv.integrable_mul hP').intervalIntegrable
        (hχ.integrable_mul hG').intervalIntegrable, hχ.integral_eq, hχ.deriv.integral_eq] at h1
      have h2 := integral_by_parts_bump hG' hH hχ
      simp only [sub_mul]
      rw [integral_sub (hχ.deriv.integrable_mul hP') (hχ.deriv.integrable_mul hHc)]
      linear_combination h1 - h2
  obtain ⟨C, hC⟩ := exists_bound_primitive hαβ hG
  have hIoo : Ioo α β ∈ 𝓝[<] β := Ioo_mem_nhdsLT hαβ
  have hlim1 : Tendsto P (𝓝[<] β) (𝓝 0) := by
    have := (hP β ⟨hαβ, le_rfl⟩).tendsto
    rw [hPβ] at this
    exact this.mono_left (nhdsWithin_le_iff.2 (mem_of_superset hIoo Ioo_subset_Ioc_self))
  have hlim2 : Tendsto (fun y => ∫ t in β..y, G t) (𝓝[<] β) (𝓝 0) := by
    refine squeeze_zero_norm' hC ?_
    have : Tendsto (fun y => C * (β - y)) (𝓝 β) (𝓝 (C * (β - β))) :=
      ((continuous_const.sub continuous_id).const_mul C).tendsto β
    rw [sub_self, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hK0 : K = 0 := by
    have h1 : Tendsto (fun y => P y - ∫ t in β..y, G t) (𝓝[<] β) (𝓝 0) := by simpa using hlim1.sub hlim2
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
    filter_upwards [hIoo] with y hy
    exact (hK y hy).symm
  intro y hy
  rcases hy.2.lt_or_eq with hlt | rfl
  · exact sub_eq_zero.1 ((hK y ⟨hy.1, hlt⟩).trans hK0)
  · rw [hPβ, intervalIntegral.integral_same]

end ShearStability.Mode
