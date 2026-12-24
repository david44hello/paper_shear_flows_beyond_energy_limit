-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.TestForms

/-!
# The functionals over the cross-section: linearity and limits
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {C : Domain} {k : ℝ × ℝ}

theorem Domain.IsWavevector.neg (h : C.IsWavevector k) : C.IsWavevector (-k) := fun hp => by
  obtain ⟨m, hm⟩ := h hp
  exact ⟨-m, by simp [hm]⟩

theorem Domain.IsWavevector.sub {k' : ℝ × ℝ} (h : C.IsWavevector k) (h' : C.IsWavevector k') : C.IsWavevector (k - k') := fun hp => by
  obtain ⟨m, hm⟩ := h hp
  obtain ⟨m', hm'⟩ := h' hp
  exact ⟨m - m', by simp [hm, hm']⟩

theorem Domain.unitCell_subset_window (C : Domain) : C.unitCell ⊆ C.window 1 := fun p hp =>
  ⟨abs_lt.2 ⟨by linarith [hp.1.1], hp.1.2⟩, hp.2.1, fun h => abs_lt.2 ⟨by linarith [(hp.2.2 h).1], (hp.2.2 h).2⟩⟩

theorem memLp_unit {E : Type*} [NormedAddCommGroup E] {f : Point → E} (hf : MemLp f 2 (C.windowMeasure 1)) :
    MemLp f 2 (volume.restrict C.unitCell) :=
  hf.mono_measure (Measure.restrict_mono C.unitCell_subset_window le_rfl)

theorem Domain.measurableSet_unitCell (C : Domain) : MeasurableSet C.unitCell := by
  have h1 : MeasurableSet {p : Point | p.1 ∈ Ioo (0 : ℝ) 1} := measurable_fst measurableSet_Ioo
  have h2 : MeasurableSet {p : Point | C.height p < 1} := measurableSet_lt C.continuous_height.measurable measurable_const
  have h3 : MeasurableSet {p : Point | ¬ C.IsPipe → p.2.2 ∈ Ioo (0 : ℝ) 1} := by
    by_cases hp : C.IsPipe
    · simp [hp]
    · have h4 : MeasurableSet {p : Point | p.2.2 ∈ Ioo (0 : ℝ) 1} := (measurable_snd.comp measurable_snd) measurableSet_Ioo
      simpa only [hp, not_false_eq_true, forall_const] using h4
  exact h1.inter (h2.inter h3)

/-! ## Linearity in the test field -/

theorem gradientC_add {φ ψ : Point → CVec} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (p : Point) :
    gradientC (φ + ψ) p = gradientC φ p + gradientC ψ p := by
  ext ji
  have h1 : DifferentiableAt ℝ (fun x => φ x ji.2) p := (((contDiff_piLp 2).1 hφ ji.2).differentiable (by simp)) p
  have h2 : DifferentiableAt ℝ (fun x => ψ x ji.2) p := (((contDiff_piLp 2).1 hψ ji.2).differentiable (by simp)) p
  change fderiv ℝ (fun x => φ x ji.2 + ψ x ji.2) p (axis ji.1) = fderiv ℝ (fun x => φ x ji.2) p (axis ji.1) + fderiv ℝ (fun x => ψ x ji.2) p (axis ji.1)
  rw [fderiv_fun_add h1 h2]
  rfl

theorem gradientC_smul {φ : Point → CVec} (hφ : ContDiff ℝ ∞ φ) (c : ℂ) (p : Point) : gradientC (c • φ) p = c • gradientC φ p := by
  ext ji
  have h1 : DifferentiableAt ℝ (fun x => φ x ji.2) p := (((contDiff_piLp 2).1 hφ ji.2).differentiable (by simp)) p
  change fderiv ℝ (fun x => c * φ x ji.2) p (axis ji.1) = c * fderiv ℝ (fun x => φ x ji.2) p (axis ji.1)
  rw [fderiv_const_mul h1]
  rfl

theorem gradientC_zero : gradientC (0 : Point → CVec) = 0 := by
  ext p ji
  change fderiv ℝ (fun _ : Point => (0 : ℂ)) p (axis ji.1) = 0
  simp

/-- The fields with the wavevector `k` form a linear space. -/
noncomputable def waveSubmodule (C : Domain) (k : ℝ × ℝ) : Submodule ℂ (Point → CVec) where
  carrier := {φ | IsWaveField C k φ}
  zero_mem' := IsWaveField.zero C k
  add_mem' := fun h h' => h.add h'
  smul_mem' := fun c _ h => h.smul c

variable {F : ShearFlow} {w : Point → CVec} {G : Point → CMat}

theorem unitPair_add (hw : MemLp w 2 (C.windowMeasure 1)) {χ χ' : Point → CVec} (h : IsWaveField C k χ) (h' : IsWaveField C k χ') :
    unitPair C w (χ + χ') = unitPair C w χ + unitPair C w χ' := by
  rw [unitPair, unitPair, unitPair, ← integral_add
    (integrable_dot (memLp_unit hw) (memLp_unit (memLp_window_of_continuous _ _ h.smooth.continuous)))
    (integrable_dot (memLp_unit hw) (memLp_unit (memLp_window_of_continuous _ _ h'.smooth.continuous)))]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp [mul_add, Finset.sum_add_distrib]

theorem unitPair_smul (c : ℂ) (χ : Point → CVec) : unitPair C w (c • χ) = c * unitPair C w χ := by
  rw [unitPair, unitPair, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Finset.mul_sum, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem integrable_unitLin (hF : F.Admissible) (ν : ℝ) (hw : MemLp w 2 (F.domain.windowMeasure 1))
    (hG : MemLp G 2 (F.domain.windowMeasure 1)) {χ : Point → CVec} (hχ : ContDiff ℝ ∞ χ) :
    Integrable (fun p => -ν * ∑ ji, G p ji * gradientC χ p ji - F.base p * ∑ i, G p (0, i) * χ p i
      - (∑ j, w p j * (partialD j F.base p : ℂ)) * χ p 0 + F.rotation * (w p 1 * χ p 0 - w p 0 * χ p 1)) (volume.restrict F.domain.unitCell) := by
  simp only [linDensity_eq]
  exact ((integrable_dot (memLp_unit hw) (memLp_unit (memLp_linVec hF hχ.continuous))).add
    (integrable_dot (memLp_unit hG) (memLp_unit (memLp_linMat hF hχ.continuous)))).sub
      ((integrable_dot (memLp_unit hG) (memLp_unit (memLp_gradientC hχ))).const_mul _)

theorem unitLin_add (hF : F.Admissible) (ν : ℝ) (hw : MemLp w 2 (F.domain.windowMeasure 1)) (hG : MemLp G 2 (F.domain.windowMeasure 1))
    {χ χ' : Point → CVec} (h : ContDiff ℝ ∞ χ) (h' : ContDiff ℝ ∞ χ') :
    unitLin F ν w G (χ + χ') = unitLin F ν w G χ + unitLin F ν w G χ' := by
  rw [unitLin, unitLin, unitLin, ← integral_add (integrable_unitLin hF ν hw hG h) (integrable_unitLin hF ν hw hG h')]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [gradientC_add h h' p, Pi.add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem unitLin_smul (ν : ℝ) (c : ℂ) {χ : Point → CVec} (h : ContDiff ℝ ∞ χ) : unitLin F ν w G (c • χ) = c * unitLin F ν w G χ := by
  rw [unitLin, unitLin, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have e1 : ∑ ji, G p ji * (c • gradientC χ p) ji = c * ∑ ji, G p ji * gradientC χ p ji := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have e2 : ∑ i, G p (0, i) * (c • χ) p i = c * ∑ i, G p (0, i) * χ p i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring
  simp only [gradientC_smul h c p, e1, e2]
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem unitPair_zero : unitPair C w 0 = 0 := by simp [unitPair]

theorem unitLin_zero (ν : ℝ) : unitLin F ν w G 0 = 0 := by simp [unitLin, gradientC_zero]

theorem unitConv_zero (w w' : Point → CVec) : unitConv C 0 w w' = 0 := by simp [unitConv, gradientC_zero]

/-! ## Limits of smooth fields -/

/-- A pairing over the cross-section that vanishes for all smooth fields with the wavevector `k` vanishes for the weak ones. -/
theorem IsWeakWave.pairing_eq_zero (hw : IsWeakWave C k w G) {a : Point → CVec} {b : Point → CMat} (ha : MemLp a 2 (C.windowMeasure 1))
    (hb : MemLp b 2 (C.windowMeasure 1))
    (h : ∀ ψ, IsWaveField C k ψ → ∫ p in C.unitCell, (∑ i, ψ p i * a p i + ∑ ji, gradientC ψ p ji * b p ji) = 0) :
    ∫ p in C.unitCell, (∑ i, w p i * a p i + ∑ ji, G p ji * b p ji) = 0 := by
  have hsub : (C.windowMeasure 1).restrict C.unitCell = volume.restrict C.unitCell := by
    rw [Domain.windowMeasure, Measure.restrict_restrict C.measurableSet_unitCell, inter_eq_left.2 C.unitCell_subset_window]
  obtain ⟨ℓ, hℓ⟩ := exists_dotForm (ha.indicator C.measurableSet_unitCell.nullMeasurableSet)
  obtain ⟨m, hm⟩ := exists_dotForm (hb.indicator C.measurableSet_unitCell.nullMeasurableSet)
  have key : ∀ v H, MemLp v 2 (C.windowMeasure 1) → MemLp H 2 (C.windowMeasure 1) →
      ℓ (winOf C 1 v H).fst + m (winOf C 1 v H).snd = ∫ p in C.unitCell, (∑ i, v p i * a p i + ∑ ji, H p ji * b p ji) := by
    intro v H hv hH
    rw [integral_add (integrable_dot (memLp_unit hv) (memLp_unit ha)) (integrable_dot (memLp_unit hH) (memLp_unit hb)), hℓ, hm, ← hsub,
      ← integral_indicator C.measurableSet_unitCell, ← integral_indicator C.measurableSet_unitCell]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [(winOf_ae hv hH).1] with p hp
      by_cases hmem : p ∈ C.unitCell <;> simp [indicator, hmem, hp]
    · refine integral_congr_ae ?_
      filter_upwards [(winOf_ae hv hH).2] with p hp
      by_cases hmem : p ∈ C.unitCell <;> simp [indicator, hmem, hp]
  obtain ⟨hmem, ψ, hψ, hlim⟩ := hw
  have hc : Continuous fun W : WinPair C 1 => ℓ W.fst + m W.snd :=
    (ℓ.continuous.comp (WithLp.fstL 2 ℂ _ _).continuous).add (m.continuous.comp (WithLp.sndL 2 ℂ _ _).continuous)
  have h1 := (hc.tendsto _).comp (hlim 1)
  have h2 : (fun W : WinPair C 1 => ℓ W.fst + m W.snd) ∘ (fun n => winOf C 1 (ψ n) (gradientC (ψ n))) = fun _ => 0 := by
    funext n
    exact (key _ _ (memLp_window_of_continuous _ _ (hψ n).smooth.continuous) (memLp_gradientC (hψ n).smooth)).trans (h _ (hψ n))
  rw [h2] at h1
  rw [← key w G (hmem 1).1 (hmem 1).2]
  exact tendsto_nhds_unique h1 tendsto_const_nhds

end ShearStability
