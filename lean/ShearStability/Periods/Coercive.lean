-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.ComponentSum
public import ShearStability.Periods.NearWave
public import ShearStability.Periods.SameWave
public import ShearStability.Periods.WindowPlace
public import ShearStability.Periods.WinForm

/-!
# The energy form controls the distance to the critical disturbances of constant amplitude, for all periods
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable (F : ShearFlow)

/-- The estimate near one wavevector. -/
theorem near_wave_estimate (hF : F.Admissible) (fam : CriticalFamily F) {L η : ℝ} (hL : 0 < L) (hη : 0 < η) {k₀ : ℝ × ℝ}
    (hk₀ : F.domain.IsWavevector k₀) (h0 : k₀ ≠ 0) :
    ∃ r > 0, ∃ M > 0, ∀ k, F.domain.IsWavevector k → dist k k₀ < r → ∀ ψ, IsWaveField F.domain k ψ →
      ‖fam.off L (winOf F.domain L ψ (gradientC ψ))‖ ^ 2 ≤ η * ‖winOf F.domain L ψ (gradientC ψ)‖ ^ 2
        + M * winEnergy F L F.supViscosity (winOf F.domain L ψ (gradientC ψ)) := by
  obtain ⟨M, hM, hsame⟩ := same_wave_estimate F hF (supViscosity_pos F hF) fam hL hk₀ h0
  obtain ⟨r, hr, K, hK, hnear⟩ := exists_near_wave F.domain hL hk₀ h0
  obtain ⟨Q, hQ0, hQ⟩ := exists_winEnergy_lipschitz F hF L F.supViscosity
  set P := ‖fam.off L‖ with hP
  have hP0 : 0 ≤ P := norm_nonneg _
  set A := 2 * M * (Q * 3) * K + 2 * P ^ 2 * K with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨min r (min (1 / K) (η / (A + 1))), by positivity, 2 * M, by positivity, fun k hk hdist ψ hψ => ?_⟩
  have hd1 : dist k k₀ < r := hdist.trans_le (min_le_left _ _)
  have hd2 : K * dist k k₀ ≤ 1 := by
    have := (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    rw [le_div_iff₀ hK] at this
    linarith
  have hd3 : A * dist k k₀ ≤ η := by
    have := (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [dist_nonneg (x := k) (y := k₀)]
  obtain ⟨ψ', hψ', hclose⟩ := hnear k hk hd1 ψ hψ
  set W := winOf F.domain L ψ (gradientC ψ)
  set W' := winOf F.domain L ψ' (gradientC ψ')
  set ρ := dist k k₀ with hρ
  have hρ0 : 0 ≤ ρ := dist_nonneg
  have hW : 0 ≤ ‖W‖ := norm_nonneg _
  have hdiff : ‖W - W'‖ ≤ K * ρ * ‖W‖ := hclose
  have hdiff1 : ‖W - W'‖ ≤ ‖W‖ := hdiff.trans (by nlinarith)
  have hW' : ‖W'‖ ≤ 2 * ‖W‖ := by
    have := norm_sub_norm_le W' W
    rw [norm_sub_rev] at this
    linarith
  have h1 : ‖fam.off L W‖ ≤ ‖fam.off L W'‖ + P * (K * ρ * ‖W‖) := by
    have h : fam.off L W = fam.off L W' + fam.off L (W - W') := by rw [← map_add]; congr 1; abel
    rw [h]
    refine (norm_add_le _ _).trans (add_le_add le_rfl (((fam.off L).le_opNorm _).trans ?_))
    exact mul_le_mul_of_nonneg_left hdiff hP0
  have h2 : ‖fam.off L W‖ ^ 2 ≤ 2 * ‖fam.off L W'‖ ^ 2 + 2 * (P * (K * ρ * ‖W‖)) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by nlinarith [sq_nonneg (‖fam.off L W'‖ - P * (K * ρ * ‖W‖))])
  have h3 : ‖fam.off L W'‖ ^ 2 ≤ M * winEnergy F L F.supViscosity W' := hsame ψ' hψ'
  have h4 : winEnergy F L F.supViscosity W' ≤ winEnergy F L F.supViscosity W + Q * 3 * (K * ρ) * ‖W‖ ^ 2 := by
    have h := (abs_le.1 (hQ W W')).1
    have h5 : Q * (‖W‖ + ‖W'‖) * ‖W - W'‖ ≤ Q * (3 * ‖W‖) * (K * ρ * ‖W‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hQ0) hdiff (norm_nonneg _) (by positivity)
    nlinarith [h, h5]
  have h6 : (P * (K * ρ * ‖W‖)) ^ 2 ≤ P ^ 2 * (K * ρ) * ‖W‖ ^ 2 := by
    have : (K * ρ) ^ 2 ≤ K * ρ := by nlinarith [mul_nonneg hK.le hρ0]
    calc (P * (K * ρ * ‖W‖)) ^ 2 = P ^ 2 * ‖W‖ ^ 2 * (K * ρ) ^ 2 := by ring
      _ ≤ P ^ 2 * ‖W‖ ^ 2 * (K * ρ) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have h7 : A * ρ * ‖W‖ ^ 2 ≤ η * ‖W‖ ^ 2 := mul_le_mul_of_nonneg_right hd3 (by positivity)
  have h8 := mul_le_mul_of_nonneg_left h4 hM.le
  have h9 : A * ρ * ‖W‖ ^ 2 = 2 * (M * (Q * 3 * (K * ρ) * ‖W‖ ^ 2)) + 2 * (P ^ 2 * (K * ρ) * ‖W‖ ^ 2) := by
    rw [hA]; ring
  nlinarith [h2, h3, h6, h7, h8, h9]

theorem isClosed_wavevectors (C : Domain) : IsClosed {k : ℝ × ℝ | C.IsWavevector k} := by
  by_cases hp : C.IsPipe
  · have h : {k : ℝ × ℝ | C.IsWavevector k} = Prod.snd ⁻¹' (Set.range ((↑) : ℤ → ℝ)) := by
      ext k
      simp only [Domain.IsWavevector, hp, forall_const, mem_setOf_eq, mem_preimage, mem_range]
      exact ⟨fun ⟨m, hm⟩ => ⟨m, hm.symm⟩, fun ⟨m, hm⟩ => ⟨m, hm.symm⟩⟩
    rw [h]
    exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage continuous_snd
  · have h : {k : ℝ × ℝ | C.IsWavevector k} = univ := by
      ext k
      simp [Domain.IsWavevector, hp]
    rw [h]
    exact isClosed_univ

/-- The energy form at `ν^*` is nonnegative on fields with one wavevector. -/
theorem winEnergy_nonneg (hF : F.Admissible) {L : ℝ} (hL : 0 < L) {k : ℝ × ℝ} (hk : F.domain.IsWavevector k) {ψ : Point → CVec}
    (hψ : IsWaveField F.domain k ψ) : 0 ≤ winEnergy F L F.supViscosity (winOf F.domain L ψ (gradientC ψ)) := by
  rcases eq_or_ne k 0 with rfl | h0
  · rw [winEnergy_of_zero F hF hL _ hψ]
    exact mul_nonneg (supViscosity_pos F hF).le (by positivity)
  · rw [hψ.isWeakWave.winEnergy_eq F hF hL]
    refine mul_nonneg ?_ (waveEnergy_nonneg F hF hk h0 hψ.isWeakWave)
    have h1 : 0 ≤ F.domain.windowVol L := by
      cases F.domain <;> simp only [Domain.windowVol] <;> positivity
    have h2 : 0 ≤ F.domain.turnVol := by
      cases F.domain <;> simp only [Domain.turnVol] <;> positivity
    exact div_nonneg h1 h2

/-- The estimate for single wavevectors, with one constant for all of them. -/
theorem single_wave_estimate (hF : F.Admissible) (fam : CriticalFamily F) {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    ∃ M > 0, ∀ k, F.domain.IsWavevector k → ∀ ψ, IsWaveField F.domain k ψ →
      ‖fam.off L (winOf F.domain L ψ (gradientC ψ))‖ ^ 2 ≤ η * ‖winOf F.domain L ψ (gradientC ψ)‖ ^ 2
        + M * winEnergy F L F.supViscosity (winOf F.domain L ψ (gradientC ψ)) := by
  obtain ⟨r₀, hr₀, R₀, hR₀, M₀, hM₀, hfar⟩ := far_wave_estimate F hF hL (supViscosity_pos F hF)
  let A : Set (ℝ × ℝ) := {k | F.domain.IsWavevector k} ∩ (Metric.closedBall 0 R₀ ∩ {k | r₀ ≤ ‖k‖})
  have hA : IsCompact A := ((isCompact_closedBall 0 R₀).inter_right (isClosed_le continuous_const continuous_norm)).inter_left
    (isClosed_wavevectors _)
  have hne : ∀ k ∈ A, k ≠ 0 := by
    rintro k ⟨-, -, hk⟩ rfl
    simp only [mem_setOf_eq, norm_zero] at hk
    linarith
  choose! r hr M hM hest using fun k (hk : k ∈ A) => near_wave_estimate F hF fam hL hη hk.1 (hne k hk)
  obtain ⟨t, ht⟩ := hA.elim_nhds_subcover' (fun k _ => Metric.ball k (r k)) fun k hk => Metric.ball_mem_nhds _ (hr k hk)
  have hsum : ∀ k ∈ t, M k ≤ ∑ k' ∈ t, M k' := fun k hk =>
    Finset.single_le_sum (f := fun k' : A => M k') (fun k' _ => (hM k' k'.2).le) hk
  have hsum0 : 0 ≤ ∑ k' ∈ t, M k' := Finset.sum_nonneg fun k' _ => (hM k' k'.2).le
  set P := ‖fam.off L‖
  refine ⟨P ^ 2 * M₀ + ∑ k ∈ t, M k + 1, by positivity, fun k hk ψ hψ => ?_⟩
  have hE := winEnergy_nonneg F hF hL hk hψ
  set W := winOf F.domain L ψ (gradientC ψ)
  by_cases hkA : k ∈ A
  · obtain ⟨k₀, hk₀t, hk₀⟩ := mem_iUnion₂.1 (ht hkA)
    refine (hest k₀ k₀.2 k hk hk₀ ψ hψ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hE))
    have := hsum k₀ hk₀t
    nlinarith [mul_nonneg (sq_nonneg P) hM₀.le]
  · have hfar' : ‖k‖ < r₀ ∨ R₀ < ‖k‖ := by
      by_contra hcon
      push Not at hcon
      exact hkA ⟨hk, by simpa using hcon.2, hcon.1⟩
    have h1 := hfar k hk hfar' ψ hψ
    have h2 : ‖fam.off L W‖ ^ 2 ≤ P ^ 2 * ‖W‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((fam.off L).le_opNorm W) 2
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg P)
    have h4 : 0 ≤ η * ‖W‖ ^ 2 := by positivity
    have h5 := mul_nonneg hsum0 hE
    nlinarith [h2, h3, h4, h5, hE]

variable {F} {D : Domain}

/-- The estimate for the test fields of a domain with periods. -/
theorem coercive_test (hF : F.Admissible) (fam : CriticalFamily F) {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    ∃ M > 0, ∀ D : Domain, D.PosPeriods → D.IsPeriodic → (D.IsPipe ↔ F.domain.IsPipe) → ∀ φ, IsTestField D φ →
      ∫ h in D.places, ‖fam.off L (testWin F.domain L φ h)‖ ^ 2 ≤ η * (∫ h in D.places, ‖testWin F.domain L φ h‖ ^ 2)
        + M * (∫ h in D.places, winEnergy F L F.supViscosity (testWin F.domain L φ h)) := by
  obtain ⟨M, hM, hest⟩ := single_wave_estimate F hF fam hL hη
  obtain ⟨T, hT⟩ := exists_winForm F hF L F.supViscosity
  refine ⟨M, hM, fun D hD hper hk φ hφ => ?_⟩
  obtain ⟨ψ, hψ, hsum⟩ := exists_components (F := F) hD hper hk hφ
  obtain ⟨hp₁, hp₂⟩ := period_pos hD hper
  have e1 : ∀ W : WinPair F.domain L, (inner ℂ W (((fam.off L).adjoint.comp (fam.off L)) W)).re = ‖fam.off L W‖ ^ 2 := fun W => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have e2 : ∀ W : WinPair F.domain L, (inner ℂ W (ContinuousLinearMap.id ℂ _ W)).re = ‖W‖ ^ 2 := fun W => by
    rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h1 := hsum L ((fam.off L).adjoint.comp (fam.off L))
  have h2 := hsum L (ContinuousLinearMap.id ℂ _)
  have h3 := hsum L T
  simp only [e1] at h1
  simp only [e2] at h2
  simp only [← hT] at h3
  have h := hasSum_le (fun n => hest _ (isWavevector_latticeVector hper hk n) (ψ n) (hψ n)) h1
    ((h2.mul_left η).add (h3.mul_left M))
  have hpos : 0 < (D.period₁ * D.period₂)⁻¹ := by positivity
  refine le_of_mul_le_mul_left (h.trans_eq ?_) hpos
  ring

/-- `ν^*` is an energy limit for all periods. -/
theorem energyForm_test_nonneg (hF : F.Admissible) (D : Domain) (hD : D.PosPeriods) (hper : D.IsPeriodic)
    (hk : D.IsPipe ↔ F.domain.IsPipe) {φ : Point → Vec} (hφ : IsTestField D φ) {L : ℝ} (hL : 0 < L) :
    0 ≤ ∫ h in D.places, winEnergy F L F.supViscosity (testWin F.domain L φ h) := by
  obtain ⟨T, hT⟩ := exists_winForm F hF L F.supViscosity
  obtain ⟨ψ, hψ, hsum⟩ := exists_components (F := F) hD hper hk hφ
  obtain ⟨hp₁, hp₂⟩ := period_pos hD hper
  have h3 := hsum L T
  simp only [← hT] at h3
  have h := h3.nonneg fun n => winEnergy_nonneg F hF hL (isWavevector_latticeVector hper hk n) (hψ n)
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h

end ShearStability
