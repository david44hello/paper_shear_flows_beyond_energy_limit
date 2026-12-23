-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.WaveForm
public import ShearStability.Concrete.Compactness

/-!
# One finite measure for all windows, and Poincaré's inequality for one wavevector

The measure `wideMeasure` is a sum of small multiples of the measures of the windows. For a field with one wavevector the norm for this
measure is the norm over the cross-section. So a sequence that converges over the cross-section converges in all windows.
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C : Domain} {k : ℝ × ℝ}

/-! ## Windows are bounded -/

theorem Domain.exists_compact_window (C : Domain) (L : ℝ) : ∃ K : Set Point, IsCompact K ∧ C.window L ⊆ K := by
  refine ⟨Icc (-(max L 1)) (max L 1) ×ˢ Icc (-1) 1 ×ˢ Icc (-(max L 1)) (max L 1),
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), ?_⟩
  rintro ⟨x, y, z⟩ ⟨hx, hh, hz⟩
  have hL := le_max_left L 1
  have h1 := le_max_right L 1
  have key : |y| ≤ 1 ∧ |z| ≤ max L 1 := by
    have hch : |y| < 1 → |z| < L → |y| ≤ 1 ∧ |z| ≤ max L 1 := fun h₁ h₂ => ⟨h₁.le, h₂.le.trans hL⟩
    have hpi : √(y ^ 2 + z ^ 2) < 1 → |y| ≤ 1 ∧ |z| ≤ max L 1 := fun h => by
      have h' := sqrt_lt_one_iff.1 h
      exact ⟨(sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg z]),
        ((sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg y])).trans h1⟩
    cases C with
    | channel Lx Lz => exact hch hh (hz fun h => h)
    | infiniteChannel => exact hch hh (hz fun h => h)
    | pipe Lx => exact hpi hh
    | infinitePipe => exact hpi hh
  exact ⟨abs_le.1 (hx.le.trans hL), abs_le.1 key.1, abs_le.1 key.2⟩

theorem memLp_window (C : Domain) (L : ℝ) {E : Type*} [NormedAddCommGroup E] [SecondCountableTopologyEither Point E]
    {f : Point → E} (hf : Continuous f) : MemLp f 2 (C.windowMeasure L) := by
  obtain ⟨K, hK, hsub⟩ := C.exists_compact_window L
  have : IsFiniteMeasure (C.windowMeasure L) :=
    ⟨by rw [Domain.windowMeasure, Measure.restrict_apply_univ]; exact (measure_mono hsub).trans_lt hK.measure_lt_top⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem (C.measurableSet_window L)] with p hp using hB p (hsub hp)

theorem IsWaveField.isSquare_window {ψ : Point → CVec} (hψ : IsWaveField C k ψ) (L : ℝ) :
    IsSquare (C.windowMeasure L) ψ (gradientC ψ) :=
  ⟨memLp_window C L hψ.smooth.continuous, memLp_window C L (wave_continuous_gradientC hψ.smooth)⟩

theorem Domain.unitMeasure_le (C : Domain) : C.unitMeasure ≤ C.windowMeasure 2 := Measure.restrict_mono C.wave_unitCell_subset_window le_rfl

theorem IsWaveField.isSquare_unit {ψ : Point → CVec} (hψ : IsWaveField C k ψ) : IsSquare C.unitMeasure ψ (gradientC ψ) :=
  (hψ.isSquare_window 2).mono C.unitMeasure_le

/-! ## Square integrals -/

theorem eLpNorm_sq_eq {E : Type*} [NormedAddCommGroup E] {μ : Measure Point} {f : Point → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ p, ‖f p‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) two_ne_zero hf
  simpa using h

theorem memLp_two_of_lintegral {E : Type*} [NormedAddCommGroup E] {μ : Measure Point} {f : Point → E}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ p, ‖f p‖ₑ ^ 2 ∂μ ≠ ⊤) : MemLp f 2 μ := by
  rw [← eLpNorm_sq_eq hf] at h
  exact lt_top_iff_ne_top.2 fun h' => h (by simp [h'])

theorem norm_toLp_sq {E : Type*} [NormedAddCommGroup E] {μ : Measure Point} {f : Point → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = (∫⁻ p, ‖f p‖ₑ ^ 2 ∂μ).toReal := by
  rw [Lp.norm_toLp, ← ENNReal.toReal_pow, eLpNorm_sq_eq hf.aestronglyMeasurable]

/-! ## The measure for all windows -/

/-- The weight of the window `n + 1`. -/
noncomputable def Domain.weight (C : Domain) (n : ℕ) : ℝ≥0∞ :=
  2⁻¹ ^ (n + 1) * (ENNReal.ofReal (C.windowVol (n + 1) / C.turnVol))⁻¹

/-- The sum of the measures of the windows with these weights. -/
noncomputable def Domain.wideMeasure (C : Domain) : Measure Point :=
  Measure.sum fun n : ℕ => C.weight n • C.windowMeasure (n + 1)

theorem Domain.ofReal_ratio_ne_zero (C : Domain) (n : ℕ) : ENNReal.ofReal (C.windowVol (n + 1) / C.turnVol) ≠ 0 := by
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  exact C.ratio_pos (by positivity)

theorem Domain.weight_ne_zero (C : Domain) (n : ℕ) : C.weight n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by simp)) (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)

theorem Domain.weight_ne_top (C : Domain) (n : ℕ) : C.weight n ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.inv_ne_top.2 (C.ofReal_ratio_ne_zero n))

theorem Domain.lintegral_wideMeasure (C : Domain) {g : Point → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict {p | C.height p < 1}))
    (hinv : ∀ h, ∀ᵐ p ∂volume.restrict {p | C.height p < 1}, g (C.move h p) = g p) :
    ∫⁻ p, g p ∂C.wideMeasure = ∫⁻ p, g p ∂C.unitMeasure := by
  have h : ∀ n : ℕ, ∫⁻ p, g p ∂(C.weight n • C.windowMeasure (n + 1)) = 2⁻¹ ^ (n + 1) * ∫⁻ p, g p ∂C.unitMeasure := by
    intro n
    rw [lintegral_smul_measure, smul_eq_mul]
    change C.weight n * ∫⁻ p in C.window (n + 1), g p = 2⁻¹ ^ (n + 1) * ∫⁻ p in C.unitCell, g p
    rw [setLIntegral_window_eq C (by positivity) hg hinv, Domain.weight, ← mul_assoc, mul_assoc (2⁻¹ ^ (n + 1)),
      ENNReal.inv_mul_cancel (C.ofReal_ratio_ne_zero n) ENNReal.ofReal_ne_top, mul_one]
  rw [Domain.wideMeasure, lintegral_sum_measure, tsum_congr h, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_add_one,
    ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

theorem Domain.exists_window_le_wide (C : Domain) (L : ℝ) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ C.windowMeasure L ≤ c • C.wideMeasure := by
  obtain ⟨n, hn⟩ := exists_nat_ge L
  refine ⟨(C.weight n)⁻¹, ENNReal.inv_ne_top.2 (C.weight_ne_zero n), Measure.le_iff.2 fun s hs => ?_⟩
  have h₁ : C.windowMeasure L s ≤ C.windowMeasure (n + 1) s :=
    Measure.le_iff'.1 (Measure.restrict_mono (C.window_mono (by linarith)) le_rfl) s
  have h₂ : C.weight n * C.windowMeasure (n + 1) s ≤ C.wideMeasure s :=
    Measure.le_iff'.1 (Measure.le_sum (fun n : ℕ => C.weight n • C.windowMeasure (n + 1)) n) s
  rw [Measure.smul_apply, smul_eq_mul]
  calc C.windowMeasure L s ≤ (C.weight n)⁻¹ * (C.weight n * C.windowMeasure (n + 1) s) := by
        rwa [← mul_assoc, ENNReal.inv_mul_cancel (C.weight_ne_zero n) (C.weight_ne_top n), one_mul]
    _ ≤ _ := by gcongr

namespace IsWaveField

/-- The length of the field and of its gradient do not change under the motions. -/
theorem norm_move {ψ : Point → CVec} (hψ : IsWaveField C k ψ) (h : ℝ × ℝ) (p : Point) :
    ‖ψ (C.move h p)‖ = ‖ψ p‖ ∧ ‖gradientC ψ (C.move h p)‖ = ‖gradientC ψ p‖ := by
  obtain ⟨h₁, h₂⟩ := hψ.seen_eq_aux h p
  have k₁ := congrArg norm h₁
  have k₂ := congrArg norm h₂
  rw [norm_smul, wave_norm_phaseOf, one_mul, Domain.seen, C.wave_norm_turn] at k₁
  rw [norm_smul, wave_norm_phaseOf, one_mul, Domain.seenMat, C.wave_norm_turnMat] at k₂
  exact ⟨k₁, k₂⟩

theorem lintegral_wide {ψ : Point → CVec} (hψ : IsWaveField C k ψ) :
    ∫⁻ p, ‖ψ p‖ₑ ^ 2 ∂C.wideMeasure = ∫⁻ p, ‖ψ p‖ₑ ^ 2 ∂C.unitMeasure ∧
      ∫⁻ p, ‖gradientC ψ p‖ₑ ^ 2 ∂C.wideMeasure = ∫⁻ p, ‖gradientC ψ p‖ₑ ^ 2 ∂C.unitMeasure := by
  refine ⟨C.lintegral_wideMeasure (hψ.smooth.continuous.enorm.measurable.pow_const 2).aemeasurable fun h => ae_of_all _ fun p => ?_,
    C.lintegral_wideMeasure ((wave_continuous_gradientC hψ.smooth).enorm.measurable.pow_const 2).aemeasurable
      fun h => ae_of_all _ fun p => ?_⟩
  · rw [← ofReal_norm, ← ofReal_norm, (hψ.norm_move h p).1]
  · rw [← ofReal_norm, ← ofReal_norm, (hψ.norm_move h p).2]

theorem isSquare_wide {ψ : Point → CVec} (hψ : IsWaveField C k ψ) : IsSquare C.wideMeasure ψ (gradientC ψ) := by
  have h := hψ.isSquare_unit
  refine ⟨memLp_two_of_lintegral hψ.smooth.continuous.aestronglyMeasurable ?_,
    memLp_two_of_lintegral (wave_continuous_gradientC hψ.smooth).aestronglyMeasurable ?_⟩
  · rw [hψ.lintegral_wide.1, ← eLpNorm_sq_eq h.1.aestronglyMeasurable]
    exact ENNReal.pow_ne_top h.1.ne
  · rw [hψ.lintegral_wide.2, ← eLpNorm_sq_eq h.2.aestronglyMeasurable]
    exact ENNReal.pow_ne_top h.2.ne

theorem norm_wide {ψ : Point → CVec} (hψ : IsWaveField C k ψ) :
    ‖pairOf C.wideMeasure ψ (gradientC ψ)‖ = ‖pairOf C.unitMeasure ψ (gradientC ψ)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_pair, norm_sq_pair, pairOf_fst hψ.isSquare_wide,
    pairOf_snd hψ.isSquare_wide, pairOf_fst hψ.isSquare_unit, pairOf_snd hψ.isSquare_unit, norm_toLp_sq, norm_toLp_sq, norm_toLp_sq,
    norm_toLp_sq, hψ.lintegral_wide.1, hψ.lintegral_wide.2]

end IsWaveField

/-! ## Poincaré's inequality -/

theorem enorm_fderiv_axis_leC {φ : Point → CVec} (hφ : Differentiable ℝ φ) (p : Point) (j : Fin 3) :
    ‖fderiv ℝ φ p (axis j)‖ₑ ≤ ‖gradientC φ p‖ₑ := by
  rw [enorm_le_iff_norm_le, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  simp_rw [gradientC_apply (hφ p)]
  exact Finset.single_le_sum (f := fun k => ∑ i, ‖fderiv ℝ φ p (axis k) i‖ ^ 2)
    (fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ j)

theorem derivBound_gradientC {φ : Point → CVec} (hφ : ContDiff ℝ ∞ φ) : DerivBound φ fun p => ‖gradientC φ p‖ₑ ^ 2 := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hdiff : ∀ p, HasFDerivAt φ (fderiv ℝ φ p) p := fun p => (hd p).hasFDerivAt
  refine ⟨hφ.of_le (by exact_mod_cast le_top), ((wave_continuous_gradientC hφ).enorm.measurable.pow_const 2), fun x y z => ?_,
    fun x y z => ?_, fun x y z => ?_⟩
  · have hline : HasDerivAt (fun s : ℝ => ((s, y, z) : Point)) (axis 0) x :=
      (hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x z))
    have h := ((hdiff (x, y, z)).comp_hasDerivAt x hline).deriv
    change deriv (fun s => φ (s, y, z)) x = _ at h
    rw [h]
    gcongr
    exact enorm_fderiv_axis_leC hd _ 0
  · have hline : HasDerivAt (fun s : ℝ => ((x, s, z) : Point)) (axis 1) y :=
      (hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y z))
    have h := ((hdiff (x, y, z)).comp_hasDerivAt y hline).deriv
    change deriv (fun s => φ (x, s, z)) y = _ at h
    rw [h]
    gcongr
    exact enorm_fderiv_axis_leC hd _ 1
  · have hline : HasDerivAt (fun s : ℝ => ((x, y, s) : Point)) (axis 2) z :=
      (hasDerivAt_const z x).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))
    have h := ((hdiff (x, y, z)).comp_hasDerivAt z hline).deriv
    change deriv (fun s => φ (x, y, s)) z = _ at h
    rw [h]
    gcongr
    exact enorm_fderiv_axis_leC hd _ 2

/-- A box around the piece of length one. In the box but outside the piece there is only the outside of the walls. -/
theorem Domain.exists_unit_box (C : Domain) : ∃ K : Set ℝ, C.unitCell ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1 ×ˢ K ∧
    (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1 ×ˢ K, p ∉ C.unitCell → 1 ≤ C.height p) ∧ ∀ x z, 1 ≤ C.height (x, -1, z) := by
  have hch : Domain.infiniteChannel.unitCell ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, p ∉ Domain.infiniteChannel.unitCell →
        1 ≤ Domain.infiniteChannel.height p) ∧ ∀ x z, 1 ≤ Domain.infiniteChannel.height (x, -1, z) := by
    refine ⟨fun p hp => ⟨hp.1, Ioo_subset_Ioc_self (abs_lt.1 hp.2.1), hp.2.2 fun h => h⟩, fun p hp hnot => ?_, fun x z => ?_⟩
    · by_contra hlt
      exact hnot ⟨hp.1, not_le.1 hlt, fun _ => hp.2.2⟩
    · simp [Domain.height]
  have hpi : Domain.infinitePipe.unitCell ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1 ∧
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1 ×ˢ Ioc (-1 : ℝ) 1, p ∉ Domain.infinitePipe.unitCell →
        1 ≤ Domain.infinitePipe.height p) ∧ ∀ x z, 1 ≤ Domain.infinitePipe.height (x, -1, z) := by
    refine ⟨fun p hp => ?_, fun p hp hnot => ?_, fun x z => ?_⟩
    · have h := sqrt_lt_one_iff.1 hp.2.1
      exact ⟨hp.1, Ioo_subset_Ioc_self (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by nlinarith [sq_nonneg p.2.2]))),
        Ioo_subset_Ioc_self (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by nlinarith [sq_nonneg p.2.1])))⟩
    · by_contra hlt
      exact hnot ⟨hp.1, not_le.1 hlt, fun h => absurd trivial h⟩
    · exact Real.one_le_sqrt.2 (by simp [sq_nonneg])
  cases C with
  | channel Lx Lz => exact ⟨_, hch⟩
  | infiniteChannel => exact ⟨_, hch⟩
  | pipe Lx => exact ⟨_, hpi⟩
  | infinitePipe => exact ⟨_, hpi⟩

/-- Poincaré's inequality over the cross-section. -/
theorem IsWaveField.norm_unit_le {ψ : Point → CVec} (hψ : IsWaveField C k ψ) :
    ‖(pairOf C.unitMeasure ψ (gradientC ψ)).fst‖ ≤ 2 * ‖(pairOf C.unitMeasure ψ (gradientC ψ)).snd‖ := by
  borelize CVec
  obtain ⟨K, hsub, hout, hbottom⟩ := C.exists_unit_box
  have h : ∫⁻ p, ‖ψ p‖ₑ ^ 2 ∂C.unitMeasure ≤ 4 * ∫⁻ p, ‖gradientC ψ p‖ₑ ^ 2 ∂C.unitMeasure := by
    refine (lintegral_mono_set hsub).trans ((lintegral_strip_sq_le (derivBound_gradientC hψ.smooth) _ _
      fun x z => hψ.eq_zero (hbottom x z)).trans ?_)
    refine mul_le_mul' le_rfl ?_
    refine setLIntegral_le_of_ae_eq_zero (derivBound_gradientC hψ.smooth).measurable (ae_of_all _ fun p h₁ h₂ => ?_)
    rw [hψ.gradientC_eq_zero (hout p h₁ h₂)]
    simp
  have hsq := hψ.isSquare_unit
  have hfin : 4 * ∫⁻ p, ‖gradientC ψ p‖ₑ ^ 2 ∂C.unitMeasure ≠ ⊤ := by
    rw [← eLpNorm_sq_eq hsq.2.aestronglyMeasurable]
    exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hsq.2.ne)
  have hreal := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, ← norm_toLp_sq hsq.1, ← norm_toLp_sq hsq.2, ← pairOf_fst hsq, ← pairOf_snd hsq] at hreal
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  norm_num at hreal ⊢
  exact hreal

end ShearStability
