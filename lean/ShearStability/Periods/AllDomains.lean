-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Coercive
public import ShearStability.Periods.PeriodicCopy
public import ShearStability.Periods.WavePoincare

/-!
# From test fields of large boxes to all disturbances, with and without periods
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

/-! ## Test fields, with and without periods -/

theorem winEnergy_zero (F : ShearFlow) (L ν : ℝ) : winEnergy F L ν 0 = 0 := by
  have h : ∫ p in F.domain.window L, ((0 : WinPair F.domain L).fst p 0 *
      ∑ j, conj ((0 : WinPair F.domain L).fst p j) * (partialD j F.base p : ℂ)).re = 0 := by
    refine integral_eq_zero_of_ae ?_
    have h0 : ((0 : WinPair F.domain L).fst : Point → CVec) =ᵐ[F.domain.windowMeasure L] 0 := Lp.coeFn_zero _ _ _
    filter_upwards [h0] with p hp
    rw [hp]
    simp
  rw [winEnergy, h]
  simp

/-- The estimate for test fields, with and without periods. -/
theorem coercive_test_all (F : ShearFlow) (hF : F.Admissible) (fam : CriticalFamily F) {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    ∃ M > 0, ∀ D : Domain, D.PosPeriods → (D.IsPipe ↔ F.domain.IsPipe) → ∀ φ, IsTestField D φ →
      ∫ h in D.places, ‖fam.off L (testWin F.domain L φ h)‖ ^ 2 ≤ η * (∫ h in D.places, ‖testWin F.domain L φ h‖ ^ 2)
        + M * (∫ h in D.places, winEnergy F L F.supViscosity (testWin F.domain L φ h)) := by
  obtain ⟨M, hM, hest⟩ := coercive_test hF fam hL hη
  refine ⟨M, hM, fun D hD hk φ hφ => ?_⟩
  by_cases hper : D.IsPeriodic
  · exact hest D hD hper hk φ hφ
  · obtain ⟨D', hD', hper', hk', φ', hφ', hcopy⟩ := exists_periodic_copy hper hk L hφ
    rw [hcopy (fun W => ‖fam.off L W‖ ^ 2) (by simp), hcopy (fun W => ‖W‖ ^ 2) (by simp), hcopy _ (winEnergy_zero F L _)]
    exact hest D' hD' hper' hk' φ' hφ'

theorem energyForm_test_nonneg_all (F : ShearFlow) (hF : F.Admissible) (D : Domain) (hD : D.PosPeriods)
    (hk : D.IsPipe ↔ F.domain.IsPipe) {φ : Point → Vec} (hφ : IsTestField D φ) {L : ℝ} (hL : 0 < L) :
    0 ≤ ∫ h in D.places, winEnergy F L F.supViscosity (testWin F.domain L φ h) := by
  by_cases hper : D.IsPeriodic
  · exact energyForm_test_nonneg hF D hD hper hk hφ hL
  · obtain ⟨D', hD', hper', hk', φ', hφ', hcopy⟩ := exists_periodic_copy hper hk L hφ
    rw [hcopy _ (winEnergy_zero F L _)]
    exact energyForm_test_nonneg hF D' hD' hper' hk' hφ' hL

/-! ## All disturbances -/

section Places

variable {C D : Domain} {L : ℝ}

theorem integrable_norm_sq_placeL (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) (hL : 0 < L) {w : Pair D} (hw : w ∈ spaceV D) :
    MemLp (fun h => placeL hD hk L h w) 2 (volume.restrict D.places) := by
  have h := lintegral_placeL hD hk hL w
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume.restrict D.places) (f := fun h => placeL hD hk L h w) (p := 2) two_ne_zero
    (continuous_placeL hD hk L hw).aestronglyMeasurable
  have h3 : eLpNorm (fun h => placeL hD hk L h w) 2 (volume.restrict D.places) ^ 2 = ENNReal.ofReal (C.windowVol L) * ‖w‖ₑ ^ 2 := by
    rw [← h]
    simpa using h2
  have h4 : eLpNorm (fun h => placeL hD hk L h w) 2 (volume.restrict D.places) < ⊤ := by
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon] at h3
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top enorm_ne_top)) (h3.symm.trans (by simp))
  exact h4

theorem integral_norm_sq_placeL (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) (hL : 0 < L) {w : Pair D} (hw : w ∈ spaceV D) :
    ∫ h in D.places, ‖placeL hD hk L h w‖ ^ 2 = C.windowVol L * ‖w‖ ^ 2 := by
  have h := lintegral_placeL hD hk hL w
  have hi := (integrable_norm_sq_placeL hD hk hL hw).integrable_norm_pow (by norm_num)
  have h1 : ∫⁻ h in D.places, ‖placeL hD hk L h w‖ₑ ^ 2 = ENNReal.ofReal (∫ h in D.places, ‖placeL hD hk L h w‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun h => by positivity)]
    refine lintegral_congr fun h => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h1, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (C.windowVol_pos hL).le] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun h => by positivity)
    (mul_nonneg (C.windowVol_pos hL).le (by positivity))).1 h

theorem lintegral_off_placeL (hD : D.PosPeriods) (hk : D.IsPipe ↔ C.IsPipe) (hL : 0 < L) {w : Pair D} (hw : w ∈ spaceV D)
    (S : WinPair C L →L[ℂ] WinPair C L) :
    ∫⁻ h in D.places, ‖S (placeL hD hk L h w)‖ₑ ^ 2 = ENNReal.ofReal (∫ h in D.places, ‖S (placeL hD hk L h w)‖ ^ 2) := by
  have hi : Integrable (fun h => ‖S (placeL hD hk L h w)‖ ^ 2) (volume.restrict D.places) :=
    (S.comp_memLp' (integrable_norm_sq_placeL hD hk hL hw)).integrable_norm_pow (by norm_num)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun h => by positivity)]
  refine lintegral_congr fun h => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end Places

/-- Every disturbance of `V` is a limit of test fields. -/
theorem exists_seq_test {D : Domain} {w : Pair D} (hw : w ∈ spaceV D) :
    ∃ v : ℕ → Pair D, (∀ n, v n ∈ testPairs D) ∧ Tendsto v atTop (𝓝 w) := by
  rw [spaceV_eq_closure] at hw
  exact mem_closure_iff_seq_limit.1 hw

/-- **The estimate for all periods.** Up to a small multiple of the norm, the energy form at `ν^*` controls the distance to the critical disturbances
of constant amplitude, summed over all places. The constant does not depend on the domain. -/
theorem coercive_off_critical (F : ShearFlow) (hF : F.Admissible) (fam : CriticalFamily F) {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    ∃ M > 0, ∀ D : Domain, ∀ (hD : D.PosPeriods) (hk : D.IsPipe ↔ F.domain.IsPipe), ∀ w ∈ spaceV D,
      ∫⁻ h in D.places, ‖fam.off L (placeL hD hk L h w)‖ₑ ^ 2 ≤
        ENNReal.ofReal (η * ‖w‖ ^ 2 + M * (F.withDomain D).energyForm F.supViscosity w) := by
  have hvol := F.domain.windowVol_pos hL
  obtain ⟨M, hM, hest⟩ := coercive_test_all F hF fam hL (div_pos hη hvol)
  refine ⟨M * F.domain.windowVol L, by positivity, fun D hD hk w hw => ?_⟩
  -- test fields
  have htest : ∀ v ∈ testPairs D, ∫⁻ h in D.places, ‖fam.off L (placeL hD hk L h v)‖ₑ ^ 2 ≤
      ENNReal.ofReal (η * ‖v‖ ^ 2 + M * F.domain.windowVol L * (F.withDomain D).energyForm F.supViscosity v) := by
    intro v hv
    have hvV := testPairs_le_spaceV D hv
    obtain ⟨φ, hφ, h₁, h₂⟩ := hv
    have hsee : ∀ h, placeL hD hk L h v = testWin F.domain L φ h := fun h => placeL_of_test hD hk L h hφ h₁ h₂
    rw [lintegral_off_placeL hD hk hL hvV]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hest D hD hk φ hφ
    have h3 := integral_norm_sq_placeL hD hk hL hvV
    have h4 := (integral_winEnergy_placeL F hF hD hk hL F.supViscosity hvV).2
    simp only [hsee] at h3 h4 ⊢
    rw [h3, h4] at h
    refine h.trans_eq ?_
    field_simp
  -- the limit
  obtain ⟨v, hv, hlim⟩ := exists_seq_test hw
  have hcont : Continuous fun v : Pair D => ENNReal.ofReal (η * ‖v‖ ^ 2 + M * F.domain.windowVol L * (F.withDomain D).energyForm F.supViscosity v) :=
    ENNReal.continuous_ofReal.comp ((continuous_const.mul (continuous_norm.pow 2)).add (continuous_const.mul (continuous_energyForm hF hD hk _)))
  have hpoint : ∀ h, Tendsto (fun n => ‖fam.off L (placeL hD hk L h (v n))‖ₑ ^ 2) atTop (𝓝 (‖fam.off L (placeL hD hk L h w)‖ₑ ^ 2)) := fun h =>
    ((ENNReal.continuous_pow 2).comp (continuous_enorm.comp ((fam.off L).continuous.comp (placeL hD hk L h).continuous))).continuousAt.tendsto.comp hlim
  calc ∫⁻ h in D.places, ‖fam.off L (placeL hD hk L h w)‖ₑ ^ 2
      = ∫⁻ h in D.places, liminf (fun n => ‖fam.off L (placeL hD hk L h (v n))‖ₑ ^ 2) atTop :=
        lintegral_congr fun h => (hpoint h).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ h in D.places, ‖fam.off L (placeL hD hk L h (v n))‖ₑ ^ 2) atTop := by
        refine lintegral_liminf_le' fun n => ?_
        exact ((ENNReal.continuous_pow 2).comp (continuous_enorm.comp ((fam.off L).continuous.comp
          (continuous_placeL hD hk L (testPairs_le_spaceV D (hv n)))))).aemeasurable
    _ ≤ liminf (fun n => ENNReal.ofReal (η * ‖v n‖ ^ 2 + M * F.domain.windowVol L * (F.withDomain D).energyForm F.supViscosity (v n))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n => htest _ (hv n))
    _ = _ := (hcont.continuousAt.tendsto.comp hlim).liminf_eq

/-- `ν^*` is an energy limit for all periods, and without periods. -/
theorem energyForm_sup_nonneg (F : ShearFlow) (hF : F.Admissible) (D : Domain) (hD : D.PosPeriods)
    (hk : D.IsPipe ↔ F.domain.IsPipe) {w : Pair D} (hw : w ∈ spaceV D) : 0 ≤ (F.withDomain D).energyForm F.supViscosity w := by
  obtain ⟨v, hv, hlim⟩ := exists_seq_test hw
  refine ge_of_tendsto (((continuous_energyForm hF hD hk _).continuousAt.tendsto).comp hlim) (Eventually.of_forall fun n => ?_)
  have hvV := testPairs_le_spaceV D (hv n)
  obtain ⟨φ, hφ, h₁, h₂⟩ := hv n
  have hsee : ∀ h, placeL hD hk 1 h (v n) = testWin F.domain 1 φ h := fun h => placeL_of_test hD hk 1 h hφ h₁ h₂
  have h4 := (integral_winEnergy_placeL F hF hD hk one_pos F.supViscosity hvV).2
  have h := energyForm_test_nonneg_all F hF D hD hk hφ one_pos
  simp only [hsee] at h4
  rw [h4] at h
  exact (mul_nonneg_iff_of_pos_left (F.domain.windowVol_pos one_pos)).1 h

/-! ## The inequality of Poincaré -/

/-- The dissipation controls the energy, for all periods, and without periods. -/
theorem norm_fst_le (D : Domain) (hD : D.PosPeriods) {w : Pair D} (hw : w ∈ spaceV D) : ‖w.fst‖ ≤ 2 * ‖w.snd‖ := by
  by_cases hper : D.IsPeriodic
  · exact poincare D hD hper hw
  have hcell : D.region ⊆ D.cell := by
    cases D with
    | channel => exact absurd trivial hper
    | pipe => exact absurd trivial hper
    | infiniteChannel => exact fun _ hp => hp
    | infinitePipe => exact fun _ hp => sqrt_lt_one_iff.1 hp
  obtain ⟨v, hv, hlim⟩ := exists_seq_test hw
  refine le_of_tendsto_of_tendsto (((WithLp.fstL 2 ℝ (L2Vec D) (L2Mat D)).continuous.norm.tendsto w).comp hlim)
    (((continuous_const.mul (WithLp.sndL 2 ℝ (L2Vec D) (L2Mat D)).continuous.norm).tendsto w).comp hlim) (Eventually.of_forall fun n => ?_)
  obtain ⟨φ, hφ, h₁, h₂⟩ := hv n
  have hc : HasCompactSupport φ := by
    cases D <;> first | exact absurd trivial hper | exact hφ.repeats
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨ρ, hρ, hwall⟩ := hφ.zero_near_walls
  -- outside the window the field vanishes
  have hout : ∀ p ∈ D.cell, p ∉ D.window (R + 1) → φ p = 0 := fun p hp hnot => by
    by_contra hne
    have hb := hR p (subset_tsupport _ hne)
    refine hnot ⟨?_, D.cell_subset_region hp, fun _ => ?_⟩
    · linarith [LocalEq.abs_fst_le p]
    · linarith [LocalEq.abs_snd_snd_le p]
  have hsub : D.window (R + 1) ⊆ D.cell := (D.window_subset_region _).trans hcell
  have key := lintegral_window_sq_le (C := D) (contDiff_toC hφ.smooth) ⟨ρ, hρ, fun p hp => by rw [hwall p hp, toC_zero]⟩ (R + 1)
  borelize Vec
  have h₁' : ∫⁻ p, ‖(v n).fst p‖ₑ ^ 2 ∂D.boxMeasure = ∫⁻ p in D.cell, ‖φ p‖ₑ ^ 2 := lintegral_congr_ae (h₁.mono fun p hp => by simp only [hp])
  have h₂' : ∫⁻ p, ‖(v n).snd p‖ₑ ^ 2 ∂D.boxMeasure = ∫⁻ p in D.cell, ‖gradient φ p‖ₑ ^ 2 :=
    lintegral_congr_ae (h₂.mono fun p hp => by simp only [hp])
  have e1 : ‖(v n).fst‖ₑ ^ 2 ≤ ∫⁻ p in D.window (R + 1), ‖toC (φ p)‖ₑ ^ 2 := by
    rw [enorm_sq_eq_lintegral, h₁']
    refine (setLIntegral_le_of_ae_eq_zero (hφ.smooth.continuous.enorm.measurable.pow_const 2)
      (Eventually.of_forall fun p hp hnot => by rw [hout p hp hnot]; simp)).trans (lintegral_mono fun p => ?_)
    rw [← ofReal_norm, ← ofReal_norm, norm_toC]
  have e2 : ∫⁻ p in D.window (R + 1), ‖gradientC (fun p => toC (φ p)) p‖ₑ ^ 2 ≤ ‖(v n).snd‖ₑ ^ 2 := by
    rw [enorm_sq_eq_lintegral, h₂']
    refine (lintegral_mono_set hsub).trans (lintegral_mono fun p => ?_)
    rw [gradientC_toC hφ.smooth, ← ofReal_norm, ← ofReal_norm, norm_toCMat]
  have h : ‖(v n).fst‖ₑ ^ 2 ≤ 4 * ‖(v n).snd‖ₑ ^ 2 := e1.trans (key.trans (mul_le_mul_right e2 4))
  have hreal : ‖(v n).fst‖ ^ 2 ≤ 4 * ‖(v n).snd‖ ^ 2 := by
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm] at h
    exact_mod_cast h
  have hfin : ‖(v n).fst‖ ≤ 2 * ‖(v n).snd‖ := le_of_sq_le_sq (by rw [mul_pow]; linarith) (by positivity)
  exact hfin

end ShearStability
