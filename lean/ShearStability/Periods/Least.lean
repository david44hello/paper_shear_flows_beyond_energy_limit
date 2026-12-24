-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.AllDomains
public import ShearStability.Periods.Attained
public import ShearStability.Periods.FreeTest
public import ShearStability.Periods.LocalEnergy
public import ShearStability.Periods.NeutralBox
public import ShearStability.Paper.TheoremOne

/-!
# The least energy limit over all periods
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {F : ShearFlow} {k : ℝ × ℝ}

private theorem lt_neg_div {ν a P : ℝ} (ha : 0 < a) (h : ν * a + P < 0) : ν < -P / a := by
  rw [lt_div_iff₀ ha]
  linarith

private theorem neg_div_le {ν a P : ℝ} (ha : 0 ≤ a) (hν : 0 ≤ ν) (h : 0 ≤ ν * a + P) : -P / a ≤ ν :=
  div_le_of_le_mul₀ ha hν (by linarith)

/-! ## `ν^*` is an upper bound -/

theorem quotient_le_supViscosity (F : ShearFlow) (hF : F.Admissible) (D : Domain) (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe)
    {w : Pair D} (hw : w ∈ spaceV D) : -(F.withDomain D).production w.fst / ‖w.snd‖ ^ 2 ≤ F.supViscosity := by
  have h : 0 ≤ F.supViscosity * ‖w.snd‖ ^ 2 + (F.withDomain D).production w.fst := energyForm_sup_nonneg F hF D hD hk hw
  exact neg_div_le (sq_nonneg _) (supViscosity_pos F hF).le h

/-- The critical viscosity of a box is at most `ν^*`. -/
theorem criticalViscosity_le_supViscosity (F : ShearFlow) (hF : F.Admissible) (D : Domain) (hD : D.PosPeriods)
    (hk : D.IsPipe ↔ F.domain.IsPipe) : (F.withDomain D).criticalViscosity ≤ F.supViscosity := by
  refine Real.sSup_le ?_ (supViscosity_pos F hF).le
  rintro r ⟨w, hw, -, rfl⟩
  exact quotient_le_supViscosity F hF D hD hk hw

/-- A field with negative energy form at `ν` gives `ν < ν_E`. -/
theorem lt_criticalViscosity (F : ShearFlow) (hF : F.Admissible) (D : Domain) (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe)
    {ν : ℝ} {w : Pair D} (hw : w ∈ spaceV D) (hneg : (F.withDomain D).energyForm ν w < 0) : ν < (F.withDomain D).criticalViscosity := by
  have hneg' : ν * ‖w.snd‖ ^ 2 + (F.withDomain D).production w.fst < 0 := hneg
  have h3 : 0 ≤ F.supViscosity * ‖w.snd‖ ^ 2 + (F.withDomain D).production w.fst := energyForm_sup_nonneg F hF D hD hk hw
  have h4 : ∀ {a P : ℝ}, 0 ≤ F.supViscosity * a ^ 2 + P → ν * a ^ 2 + P < 0 → a ≠ 0 := by
    rintro a P h h' rfl
    linarith
  have h0 : ‖w.snd‖ ≠ 0 := h4 h3 hneg'
  have hpos : 0 < ‖w.snd‖ ^ 2 := by positivity
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact h0 (by simp)
  refine lt_of_lt_of_le ?_ (le_csSup ⟨F.supViscosity, ?_⟩ ⟨w, hw, hw0, rfl⟩)
  · exact lt_neg_div hpos hneg'
  · rintro r ⟨v, hv, -, rfl⟩
    exact quotient_le_supViscosity F hF D hD hk hv

/-! ## The density of the energy form -/

/-- The density of a field with one wavevector is the same at all places. -/
theorem energyDensityC_move (hF : F.Admissible) {ψ : Point → CVec} (hψ : IsWaveField F.domain k ψ) (ν : ℝ) (h : ℝ × ℝ) {p : Point}
    (hp : F.domain.height p < 1) : F.energyDensityC ν ψ (F.domain.move h p) = F.energyDensityC ν ψ p := by
  obtain ⟨e₁, e₂⟩ := hψ.seen_eq h p
  have k₂ := congrArg norm e₂
  rw [norm_smul, wave_norm_phaseOf, one_mul, Domain.seenMat, F.domain.wave_norm_turnMat] at k₂
  have h₁ : ψ (F.domain.move h p) = F.domain.turn h (phaseOf k h • ψ p) := by
    rw [← e₁, Domain.seen, F.domain.wave_turn_turn_neg]
  have h₂ : (F.productionC (ψ (F.domain.move h p)) (F.domain.move h p)).re = (F.productionC (ψ p) p).re := by
    rw [h₁, F.productionC_move hF h _ hp, F.productionC_smul, wave_norm_phaseOf]
    simp
  change ν * ‖gradientC ψ (F.domain.move h p)‖ ^ 2 + (F.productionC (ψ (F.domain.move h p)) (F.domain.move h p)).re = _
  rw [k₂, h₂]
  rfl

theorem integrableOn_energyDensityC (hF : F.Admissible) {ψ : Point → CVec} (hψ : IsWaveField F.domain k ψ) (ν L : ℝ) :
    IntegrableOn (F.energyDensityC ν ψ) (F.domain.window L) := by
  obtain ⟨K, -, hbd⟩ := F.exists_partialD_bound hF
  have hsq := hψ.isSquare_win L
  have i1 : Integrable (fun p => ‖ψ p‖ ^ 2) (F.domain.windowMeasure L) := hsq.1.integrable_norm_pow (by norm_num)
  have i2 : Integrable (fun p => ‖gradientC ψ p‖ ^ 2) (F.domain.windowMeasure L) := hsq.2.integrable_norm_pow (by norm_num)
  have i3 : Integrable (fun p => (F.productionC (ψ p) p).re) (F.domain.windowMeasure L) := by
    refine (i1.const_mul (3 * K)).mono' (Complex.continuous_re.comp_aestronglyMeasurable
      (F.aestronglyMeasurable_productionC hsq.1.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem (F.domain.measurableSet_window L)] with p hp
    exact (Complex.abs_re_le_norm _).trans (F.norm_productionC_le (hbd p hp.2.1) (ψ p))
  exact (i2.const_mul ν).add i3

theorem integral_window_energyDensityC (hF : F.Admissible) {ψ : Point → CVec} (hψ : IsWaveField F.domain k ψ) (ν : ℝ) {L : ℝ} (hL : 0 < L) :
    ∫ p in F.domain.window L, F.energyDensityC ν ψ p = F.domain.windowVol L / F.domain.turnVol * ∫ p in F.domain.unitCell, F.energyDensityC ν ψ p := by
  have hmeas : AEStronglyMeasurable (F.energyDensityC ν ψ) (volume.restrict {p | F.domain.height p < 1}) :=
    ((wave_continuous_gradientC hψ.smooth).norm.pow 2 |>.aestronglyMeasurable.const_mul ν).add
      (Complex.continuous_re.comp_aestronglyMeasurable (F.aestronglyMeasurable_productionC hψ.smooth.continuous.aestronglyMeasurable))
  refine (setIntegral_window_eq F.domain hL hmeas (fun h => ?_) (integrableOn_energyDensityC hF hψ ν L)).2
  filter_upwards [ae_restrict_mem F.domain.measurableSet_region] with p hp
  exact energyDensityC_move hF hψ ν h hp

theorem integral_window_eq_winEnergy {ψ : Point → CVec} (hF : F.Admissible) (hψ : IsWaveField F.domain k ψ) (ν L : ℝ) :
    ∫ p in F.domain.window L, F.energyDensityC ν ψ p = winEnergy F L ν (winOf F.domain L ψ (gradientC ψ)) := by
  obtain ⟨K, -, hbd⟩ := F.exists_partialD_bound hF
  have hsq := hψ.isSquare_win L
  have i1 : Integrable (fun p => ‖ψ p‖ ^ 2) (F.domain.windowMeasure L) := hsq.1.integrable_norm_pow (by norm_num)
  have i2 : Integrable (fun p => ‖gradientC ψ p‖ ^ 2) (F.domain.windowMeasure L) := hsq.2.integrable_norm_pow (by norm_num)
  have i3 : Integrable (fun p => (ψ p 0 * ∑ j, conj (ψ p j) * (partialD j F.base p : ℂ)).re) (F.domain.windowMeasure L) := by
    refine (i1.const_mul (3 * K)).mono' (Complex.continuous_re.comp_aestronglyMeasurable
      (F.aestronglyMeasurable_productionC hsq.1.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem (F.domain.measurableSet_window L)] with p hp
    exact (Complex.abs_re_le_norm _).trans (F.norm_productionC_le (hbd p hp.2.1) (ψ p))
  have hN2 := norm_sq_pairOf_snd hsq
  rw [← winOf_eq_pairOf] at hN2
  rw [NearWave.winEnergy_eq F hψ, hN2, ← integral_const_mul]
  exact integral_add (i2.const_mul ν) i3

/-- Below `ν^*` the energy form is negative for a smooth field with one wavevector. -/
theorem exists_wave_energy_neg (F : ShearFlow) (hF : F.Admissible) {ν : ℝ} (hν : ν < F.supViscosity) (hk : k ∈ F.criticalWavevectors) :
    ∃ ψ, IsWaveField F.domain k ψ ∧ ∫ p in F.domain.unitCell, F.energyDensityC ν ψ p < 0 := by
  have h : ¬ F.WinGap k (fun _ => True) ((F.supViscosity - ν) / 5) := fun h => not_critical_of_winGap hF (by linarith) h hk
  simp only [ShearFlow.WinGap] at h
  push Not at h
  obtain ⟨ψ, hψ, -, hlt⟩ := h
  refine ⟨ψ, hψ, ?_⟩
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (hψ.norm_winOf_le 1) 2
  have h4 : ‖winOf F.domain 1 ψ (gradientC ψ)‖ ^ 2 = ‖(winOf F.domain 1 ψ (gradientC ψ)).fst‖ ^ 2 +
    ‖(winOf F.domain 1 ψ (gradientC ψ)).snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  have h5 : winEnergy F 1 ν (winOf F.domain 1 ψ (gradientC ψ)) = winEnergy F 1 F.supViscosity (winOf F.domain 1 ψ (gradientC ψ)) -
      (F.supViscosity - ν) * ‖(winOf F.domain 1 ψ (gradientC ψ)).snd‖ ^ 2 := by
    rw [winEnergy, winEnergy]; ring
  have h6 : winEnergy F 1 ν (winOf F.domain 1 ψ (gradientC ψ)) < 0 := by
    rw [mul_pow] at h3
    rw [h5]
    have h7 : (F.supViscosity - ν) / 5 * ‖winOf F.domain 1 ψ (gradientC ψ)‖ ^ 2 ≤ (F.supViscosity - ν) / 5 * (5 * ‖(winOf F.domain 1 ψ (gradientC ψ)).snd‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  rw [← integral_window_eq_winEnergy hF hψ, integral_window_energyDensityC hF hψ ν one_pos] at h6
  by_contra hcon
  exact absurd h6 (not_lt.2 (mul_nonneg (ratio_pos' F.domain one_pos).le (not_lt.1 hcon)))

/-! ## Real fields -/

/-- The density splits into the densities of the real and of the imaginary part. -/
theorem energyDensityC_split {φ : Point → CVec} (hφ : ContDiff ℝ ∞ φ) (ν : ℝ) (p : Point) : F.energyDensityC ν φ p =
    (ν * ‖gradient (LocalEq.rePart φ) p‖ ^ 2 + F.productionDensity (LocalEq.rePart φ p) p) +
      (ν * ‖gradient (LocalEq.imPart φ) p‖ ^ 2 + F.productionDensity (LocalEq.imPart φ p) p) := by
  have e₁ : gradient (LocalEq.rePart φ) p = WithLp.toLp 2 fun i => (gradientC φ p i).re := by
    ext ji; exact LocalEq.gradient_rePart hφ p ji
  have e₂ : gradient (LocalEq.imPart φ) p = WithLp.toLp 2 fun i => (gradientC φ p i).im := by
    ext ji; exact LocalEq.gradient_imPart hφ p ji
  rw [ShearFlow.energyDensityC, norm_sq_re_im_mat, ← e₁, ← e₂]
  have e₃ : (φ p 0 * ∑ j, conj (φ p j) * (partialD j F.base p : ℂ)).re =
      F.productionDensity (LocalEq.rePart φ p) p + F.productionDensity (LocalEq.imPart φ p) p := by
    simp only [ShearFlow.productionDensity, LocalEq.rePart, LocalEq.imPart, Fin.sum_univ_three, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [e₃]
  ring

theorem production_withDomain {D : Domain} (hk : D.IsPipe ↔ F.domain.IsPipe) (f : L2Vec D) :
    (F.withDomain D).production f = ∫ p in D.cell, F.productionDensity (f p) p := by
  change ∫ p, (F.withDomain D).productionDensity (f p) p ∂D.boxMeasure = _
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [ShearFlow.productionDensity, ShearFlow.productionDensity, withDomain_base hk]

/-- The energy form of a test field as an integral of its density. -/
theorem exists_pair_energy (hF : F.Admissible) {D : Domain} (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe) {u : Point → Vec}
    (hu : IsTestField D u) (hm : MemLp u 2 D.boxMeasure ∧ MemLp (gradient u) 2 D.boxMeasure) (ν : ℝ) :
    IntegrableOn (fun p => ν * ‖gradient u p‖ ^ 2 + F.productionDensity (u p) p) D.cell ∧
      ∃ w ∈ spaceV D, (F.withDomain D).energyForm ν w = ∫ p in D.cell, (ν * ‖gradient u p‖ ^ 2 + F.productionDensity (u p) p) := by
  let f : L2Vec D := hm.1.toLp u
  let G : L2Mat D := hm.2.toLp (gradient u)
  have hf : f =ᵐ[D.boxMeasure] u := hm.1.coeFn_toLp
  have hG : G =ᵐ[D.boxMeasure] gradient u := hm.2.coeFn_toLp
  have j1 : Integrable (fun p => ‖gradient u p‖ ^ 2) D.boxMeasure := hm.2.integrable_norm_pow (by norm_num)
  have j2 : Integrable (fun p => F.productionDensity (u p) p) D.boxMeasure := by
    have h : IntegrableOn (fun q => (F.withDomain D).productionDensity (f q) q) D.cell :=
      Layers.integrable_production (F.withDomain D) (ShearFlow.withDomain_admissible hF hD hk) f
    refine Integrable.congr h ?_
    filter_upwards [hf] with p hp
    rw [ShearFlow.productionDensity, ShearFlow.productionDensity, withDomain_base hk, hp]
  refine ⟨(j1.const_mul ν).add j2, WithLp.toLp 2 (f, G), testPairs_le_spaceV D ⟨u, hu, hf, hG⟩, ?_⟩
  have e1 : ‖G‖ ^ 2 = ∫ p in D.cell, ‖gradient u p‖ ^ 2 := by
    rw [norm_sq_eq_integral G]
    refine integral_congr_ae ?_
    filter_upwards [hG] with p hp
    rw [hp]
  have e2 : (F.withDomain D).production f = ∫ p in D.cell, F.productionDensity (u p) p := by
    rw [production_withDomain hk]
    refine integral_congr_ae ?_
    filter_upwards [hf] with p hp
    rw [hp]
  change ν * ‖G‖ ^ 2 + (F.withDomain D).production f = _
  rw [e1, e2, ← integral_const_mul]
  exact (integral_add (j1.const_mul ν) j2).symm

/-- If the energy form is negative for a complex field, it is negative for its real or for its imaginary part. -/
theorem exists_energyForm_neg (hF : F.Admissible) {D : Domain} (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe) {φ : Point → CVec}
    (hφ : ContDiff ℝ ∞ φ) (h₁ : IsTestField D (LocalEq.rePart φ)) (h₂ : IsTestField D (LocalEq.imPart φ))
    (m₁ : MemLp (LocalEq.rePart φ) 2 D.boxMeasure ∧ MemLp (gradient (LocalEq.rePart φ)) 2 D.boxMeasure)
    (m₂ : MemLp (LocalEq.imPart φ) 2 D.boxMeasure ∧ MemLp (gradient (LocalEq.imPart φ)) 2 D.boxMeasure) {ν : ℝ}
    (hneg : ∫ p in D.cell, F.energyDensityC ν φ p < 0) : ∃ w ∈ spaceV D, (F.withDomain D).energyForm ν w < 0 := by
  obtain ⟨i₁, w₁, hw₁, e₁⟩ := exists_pair_energy hF hD hk h₁ m₁ ν
  obtain ⟨i₂, w₂, hw₂, e₂⟩ := exists_pair_energy hF hD hk h₂ m₂ ν
  have hsum : ∫ p in D.cell, F.energyDensityC ν φ p = (F.withDomain D).energyForm ν w₁ + (F.withDomain D).energyForm ν w₂ := by
    rw [e₁, e₂, ← integral_add i₁ i₂]
    exact integral_congr_ae (Eventually.of_forall fun p => energyDensityC_split hφ ν p)
  rw [hsum] at hneg
  by_cases h : (F.withDomain D).energyForm ν w₁ < 0
  · exact ⟨w₁, hw₁, h⟩
  · exact ⟨w₂, hw₂, by linarith⟩

/-! ## Some box has the least energy limit -/

theorem exists_box_criticalViscosity (F : ShearFlow) (hF : F.Admissible) : ∃ D : Domain, D.IsPeriodic ∧ D.PosPeriods ∧ (D.IsPipe ↔ F.domain.IsPipe) ∧
    (F.withDomain D).criticalViscosity = F.supViscosity := by
  obtain ⟨k, hkc⟩ := criticalWavevectors_nonempty F hF
  obtain ⟨D, hD, hper, hk, -, -, ⟨L, hL, hcell⟩, htest⟩ := exists_waveBox F.domain hkc.1
  refine ⟨D, hper, hD, hk, le_antisymm (criticalViscosity_le_supViscosity F hF D hD hk) (le_of_forall_lt fun ν hν => ?_)⟩
  obtain ⟨ψ, hψ, hneg⟩ := exists_wave_energy_neg F hF hν hkc
  have hint : IntegrableOn (F.energyDensityC ν ψ) D.cell := (integrableOn_energyDensityC hF hψ ν L).mono_set hcell
  -- the integral over the box is a positive multiple of the integral over the cross-section
  have hplaces := (Layers.integral_places hD hk (one_pos : (0 : ℝ) < 1) hint).2
  have hinv : ∀ h, ∫ p in F.domain.window 1, F.energyDensityC ν ψ (D.wrap (F.domain.move h p)) = ∫ p in F.domain.window 1, F.energyDensityC ν ψ p :=
    fun h => setIntegral_congr_fun (F.domain.measurableSet_window 1) fun p hp => by
      have h1 : F.domain.height (F.domain.move h p) < 1 := by rw [F.domain.wave_height_move]; exact hp.2.1
      obtain ⟨m, hm⟩ := NoNeutral.exists_wrap_eq hD hper hk (F.domain.move h p)
      change F.energyDensityC ν ψ (D.wrap (F.domain.move h p)) = _
      rw [hm, energyDensityC_move hF hψ ν _ h1, energyDensityC_move hF hψ ν _ hp.2.1]
  simp only [hinv, integral_window_energyDensityC hF hψ ν one_pos, setIntegral_const, smul_eq_mul] at hplaces
  obtain ⟨hp₁, hp₂⟩ := period_pos hD hper
  have hvol : 0 < volume.real D.places := by
    rw [places_eq hper, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc_of_le hp₁.le, Real.volume_real_Ioc_of_le hp₂.le]
    simp only [sub_zero]
    positivity
  have hnegD : ∫ p in D.cell, F.energyDensityC ν ψ p < 0 := by
    have h1 : volume.real D.places * (F.domain.windowVol 1 / F.domain.turnVol * ∫ p in F.domain.unitCell, F.energyDensityC ν ψ p) < 0 :=
      mul_neg_of_pos_of_neg hvol (mul_neg_of_pos_of_neg (ratio_pos' F.domain one_pos) hneg)
    rw [hplaces] at h1
    by_contra hcon
    exact absurd h1 (not_lt.2 (mul_nonneg (F.domain.windowVol_pos one_pos).le (not_lt.1 hcon)))
  obtain ⟨h₁, h₂⟩ := htest ψ hψ
  obtain ⟨w, hw, hE⟩ := exists_energyForm_neg hF hD hk hψ.smooth h₁ h₂ (h₁.memLp hper) (h₂.memLp hper) hnegD
  exact lt_criticalViscosity F hF D hD hk hw hE

/-- Without periods the energy limit is the least one. -/
theorem criticalViscosity_infinite (F : ShearFlow) (hF : F.Admissible) {D : Domain} (hper : ¬ D.IsPeriodic) (hk : D.IsPipe ↔ F.domain.IsPipe) :
    (F.withDomain D).criticalViscosity = F.supViscosity := by
  have hD : D.PosPeriods := by cases D <;> first | exact absurd trivial hper | trivial
  obtain ⟨k, hkc⟩ := criticalWavevectors_nonempty F hF
  refine le_antisymm (criticalViscosity_le_supViscosity F hF D hD hk) (le_of_forall_lt fun ν hν => ?_)
  obtain ⟨ψ, hψ, hneg⟩ := exists_wave_energy_neg F hF hν hkc
  obtain ⟨φ, hφ, hc, hdiv, ⟨ρ, hρ, hwall⟩, -, hnegφ⟩ := exists_local_energy_neg F hF hkc.2.1 hψ hneg
  have hrep : ∀ u : Point → Vec, HasCompactSupport u → D.Repeats u := fun u hu => by
    cases D <;> first | exact absurd trivial hper | exact hu
  have hheight : F.domain.height = D.height := LocalEq.height_eq hk
  have h₁ : IsTestField D (LocalEq.rePart φ) := by
    refine ⟨LocalEq.contDiff_rePart hφ, hrep _ (LocalEq.hasCompactSupport_rePart hc), fun p => ?_, ρ, hρ, fun p hp => LocalEq.rePart_eq_zero (hwall p (by rwa [hheight]))⟩
    rw [divergence_eq_sum_gradient]
    simp only [LocalEq.gradient_rePart hφ, ← Complex.re_sum, hdiv, Complex.zero_re]
  have h₂ : IsTestField D (LocalEq.imPart φ) := by
    refine ⟨LocalEq.contDiff_imPart hφ, hrep _ (LocalEq.hasCompactSupport_imPart hc), fun p => ?_, ρ, hρ, fun p hp => LocalEq.imPart_eq_zero (hwall p (by rwa [hheight]))⟩
    rw [divergence_eq_sum_gradient]
    simp only [LocalEq.gradient_imPart hφ, ← Complex.im_sum, hdiv, Complex.zero_im]
  have hmem : ∀ u : Point → Vec, ContDiff ℝ ∞ u → HasCompactSupport u → MemLp u 2 D.boxMeasure ∧ MemLp (gradient u) 2 D.boxMeasure := fun u hu hcu => by
    have hgc : HasCompactSupport (gradient u) := by
      refine HasCompactSupport.intro hcu fun p hp => ?_
      have hz : u =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.1 hp
      ext ji
      have h3 : (fun x => u x ji.2) =ᶠ[𝓝 p] fun _ => 0 := hz.mono fun x hx => congrArg (fun f : Vec => f ji.2) hx
      change fderiv ℝ (fun x => u x ji.2) p (axis ji.1) = 0
      rw [h3.fderiv_eq]
      simp
    exact ⟨(hu.continuous.memLp_of_hasCompactSupport hcu).mono_measure Measure.restrict_le_self,
      ((continuous_gradient hu).memLp_of_hasCompactSupport hgc).mono_measure Measure.restrict_le_self⟩
  have hcell : D.cell = {p | F.domain.height p < 1} := by
    rw [hheight]
    cases D with
    | channel => exact absurd trivial hper
    | pipe => exact absurd trivial hper
    | infiniteChannel => rfl
    | infinitePipe => exact Set.ext fun p => sqrt_lt_one_iff.symm
  rw [← hcell] at hnegφ
  obtain ⟨w, hw, hE⟩ := exists_energyForm_neg hF hD hk hφ h₁ h₂ (hmem _ h₁.smooth (LocalEq.hasCompactSupport_rePart hc))
    (hmem _ h₂.smooth (LocalEq.hasCompactSupport_imPart hc)) hnegφ
  exact lt_criticalViscosity F hF D hD hk hw hE

/-- `R^*` is the smallest energy limit over all periods. -/
theorem least_energy_limit_proof (F : ShearFlow) (hF : F.Admissible) :
    0 < F.supViscosity ∧
      (∀ D : Domain, D.PosPeriods → (D.IsPipe ↔ F.domain.IsPipe) → F.leastEnergyLimit ≤ (F.withDomain D).energyLimit) ∧
      (∃ D : Domain, D.IsPeriodic ∧ D.PosPeriods ∧ (D.IsPipe ↔ F.domain.IsPipe) ∧ (F.withDomain D).energyLimit = F.leastEnergyLimit) ∧
      ∀ D : Domain, ¬ D.IsPeriodic → (D.IsPipe ↔ F.domain.IsPipe) → (F.withDomain D).energyLimit = F.leastEnergyLimit := by
  have hν := supViscosity_pos F hF
  refine ⟨hν, fun D hD hk => ?_, ?_, fun D hper hk => ?_⟩
  · have hpos : 0 < (F.withDomain D).criticalViscosity := by
      by_cases hper : D.IsPeriodic
      · exact ShearFlow.criticalViscosity_pos _ (ShearFlow.withDomain_admissible hF hD hk) hper
      · rw [criticalViscosity_infinite F hF hper hk]
        exact hν
    exact one_div_le_one_div_of_le hpos (criticalViscosity_le_supViscosity F hF D hD hk)
  · obtain ⟨D, hper, hD, hk, h⟩ := exists_box_criticalViscosity F hF
    exact ⟨D, hper, hD, hk, by rw [ShearFlow.energyLimit, h, ShearFlow.leastEnergyLimit]⟩
  · rw [ShearFlow.energyLimit, criticalViscosity_infinite F hF hper hk, ShearFlow.leastEnergyLimit]

end ShearStability
