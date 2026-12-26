-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Concrete.Shift
public import ShearStability.Periods.Components
public import ShearStability.Periods.WindowPlace
public import ShearStability.Periods.WinForm

/-!
# Forms of a periodic test field as sums over its components
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-! ## The sum over all wavevectors -/

/-- The form `⟨V, S W⟩`. -/
noncomputable def formOf {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S : E →L[ℂ] E) : E →L⋆[ℂ] E →L[ℂ] ℂ :=
  ((ContinuousLinearMap.compL ℂ E E ℂ).flip S).comp (innerSL ℂ)

theorem formOf_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (S : E →L[ℂ] E) (V W : E) :
    formOf S V W = inner ℂ V (S W) := rfl

variable {F : ShearFlow} {D : Domain}

theorem places_eq (hper : D.IsPeriodic) : D.places = Ioc 0 D.period₁ ×ˢ Ioc 0 D.period₂ := by
  cases D <;> first | rfl | exact hper.elim

theorem period_pos (hD : D.PosPeriods) (hper : D.IsPeriodic) : 0 < D.period₁ ∧ 0 < D.period₂ := by
  cases D with
  | channel Lx Lz => exact hD
  | pipe Lx => exact ⟨hD, by simp only [Domain.period₂]; positivity⟩
  | infiniteChannel => exact hper.elim
  | infinitePipe => exact hper.elim

/-- A form of the window, summed over all places, is the sum over the components of the test field. -/
theorem exists_components (hD : D.PosPeriods) (hper : D.IsPeriodic) (hk : D.IsPipe ↔ F.domain.IsPipe) {φ : Point → Vec}
    (hφ : IsTestField D φ) : ∃ ψ : ℤ × ℤ → Point → CVec, (∀ n, IsWaveField F.domain (D.latticeVector n) (ψ n)) ∧
      ∀ L, ∀ S : WinPair F.domain L →L[ℂ] WinPair F.domain L,
        HasSum (fun n => (inner ℂ (winOf F.domain L (ψ n) (gradientC (ψ n))) (S (winOf F.domain L (ψ n) (gradientC (ψ n))))).re)
          ((D.period₁ * D.period₂)⁻¹ * ∫ h in D.places, (inner ℂ (testWin F.domain L φ h) (S (testWin F.domain L φ h))).re) := by
  choose ψ hψ hcoeff using exists_component (C := F.domain) hD hper hk hφ
  refine ⟨ψ, hψ, fun L S => ?_⟩
  obtain ⟨hp₁, hp₂⟩ := period_pos hD hper
  have hcont := continuous_testWin hD hper hk L hφ
  have h := Periods.hasSum_form_boxCoeff (formOf S) hp₁ hp₂ (testWin F.domain L φ) hcont
    (fun h => (testWin_periodic hper hk L hφ h).1) fun h => (testWin_periodic hper hk L hφ h).2
  simp only [hcoeff, formOf_apply] at h
  have h' := Complex.hasSum_re h
  rw [← places_eq hper] at h'
  convert h' using 1
  rw [Complex.smul_re, smul_eq_mul]
  congr 1
  have hint : Integrable (fun h => inner ℂ (testWin F.domain L φ h) (S (testWin F.domain L φ h))) (volume.restrict D.places) := by
    have hc : Continuous fun h => inner ℂ (testWin F.domain L φ h) (S (testWin F.domain L φ h)) :=
      hcont.inner (S.continuous.comp hcont)
    rw [places_eq hper]
    refine (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) (μ := volume)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hre := integral_re (𝕜 := ℂ) hint
  simpa only [RCLike.re_eq_complex_re] using hre

/-- In every box some test field has a negative production. -/
theorem exists_box_production_neg (F : ShearFlow) (hF : F.Admissible) : ∃ D : Domain, D.PosPeriods ∧ D.IsPeriodic ∧ (D.IsPipe ↔ F.domain.IsPipe) ∧
    ∃ φ, IsTestField D φ ∧ ∫ p, (F.withDomain D).productionDensity (φ p) p ∂D.boxMeasure < 0 := by
  by_cases hC : F.domain.IsPipe
  · have hF' : (ShearFlow.mk (.pipe 1) F.profile F.rotation).Admissible :=
      ⟨one_pos, fun h => absurd trivial h, fun _ => hF.smooth_pipe hC, fun h => absurd trivial h, fun _ => hF.shear_pipe hC,
        fun _ => hF.no_rotation_pipe hC⟩
    obtain ⟨φ, hφ, h⟩ := exists_production_neg_pipe hF'
    exact ⟨.pipe 1, one_pos, trivial, ⟨fun _ => hC, fun _ => trivial⟩, φ, hφ, h⟩
  · have hF' : (ShearFlow.mk (.channel 1 1) F.profile F.rotation).Admissible :=
      ⟨⟨one_pos, one_pos⟩, fun _ => hF.smooth_channel hC, fun h => h.elim, fun _ => hF.shear_channel hC, fun h => h.elim, fun h => h.elim⟩
    obtain ⟨φ, hφ, h⟩ := exists_production_neg_channel hF'
    exact ⟨.channel 1 1, ⟨one_pos, one_pos⟩, trivial, ⟨fun h => h.elim, fun h => absurd h hC⟩, φ, hφ, h⟩

/-- `ν^*` is positive. -/
theorem supViscosity_pos (F : ShearFlow) (hF : F.Admissible) : 0 < F.supViscosity := by
  obtain ⟨D, hD, hper, hk, φ, hφ, hneg⟩ := exists_box_production_neg F hF
  obtain ⟨w, hw, h₁, h₂⟩ := hφ.exists_pair hper
  obtain ⟨T, hT⟩ := exists_winForm F hF 1 0
  obtain ⟨ψ, hψ, hsum⟩ := exists_components (F := F) hD hper hk hφ
  obtain ⟨hp₁, hp₂⟩ := period_pos hD hper
  have h3 := hsum 1 T
  simp only [← hT] at h3
  have hint := (integral_winEnergy_placeL F hF hD hk one_pos 0 (testPairs_le_spaceV D hw)).2
  have hsee : ∀ h, placeL hD hk 1 h w = testWin F.domain 1 φ h := fun h => placeL_of_test hD hk 1 h hφ h₁ h₂
  simp only [hsee] at hint
  have hvol : 0 < F.domain.windowVol 1 := by cases F.domain <;> simp only [Domain.windowVol] <;> positivity
  have hE : (F.withDomain D).energyForm 0 w < 0 := by
    have : (F.withDomain D).energyForm 0 w = ∫ p, (F.withDomain D).productionDensity (φ p) p ∂D.boxMeasure := by
      change 0 * ‖w.snd‖ ^ 2 + ∫ p, (F.withDomain D).productionDensity (w.fst p) p ∂D.boxMeasure = _
      rw [zero_mul, zero_add]
      exact integral_congr_ae (h₁.mono fun p hp => by simp only [hp])
    rw [this]
    exact hneg
  -- one of the components has a negative production
  obtain ⟨n, hn⟩ : ∃ n, winEnergy F 1 0 (winOf F.domain 1 (ψ n) (gradientC (ψ n))) < 0 := by
    by_contra hcon
    push Not at hcon
    have h4 := h3.nonneg hcon
    rw [hint] at h4
    have h5 : (D.period₁ * D.period₂)⁻¹ * (F.domain.windowVol 1 * (F.withDomain D).energyForm 0 w) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hvol hE)
    linarith
  have hwave := hψ n
  have hkn : F.domain.IsWavevector (D.latticeVector n) := isWavevector_latticeVector hper hk n
  have h0 : D.latticeVector n ≠ 0 := fun h0 => by
    rw [h0] at hwave
    rw [winEnergy_of_zero F hF one_pos 0 hwave, zero_mul] at hn
    exact lt_irrefl _ hn
  have h6 : 0 ≤ winEnergy F 1 F.supViscosity (winOf F.domain 1 (ψ n) (gradientC (ψ n))) := by
    rw [hwave.isWeakWave.winEnergy_eq F hF one_pos]
    refine mul_nonneg (div_nonneg hvol.le ?_) (waveEnergy_nonneg F hF hkn h0 hwave.isWeakWave)
    cases F.domain <;> simp only [Domain.turnVol] <;> positivity
  rw [NearWave.winEnergy_eq F hwave] at h6 hn
  by_contra hcon
  have h7 : F.supViscosity * ‖(winOf F.domain 1 (ψ n) (gradientC (ψ n))).snd‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) (by positivity)
  linarith

end ShearStability
