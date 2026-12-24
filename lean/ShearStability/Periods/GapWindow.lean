-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Periods.Coercive

/-!
# The gap of the energy form at one wavevector, in the window of length one
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable (F : ShearFlow) {k : ℝ × ℝ}

/-- The energy form at viscosity `ν` is coercive on the fields with the wavevector `k` that satisfy the condition `P`. -/
def ShearFlow.GapOn (ν : ℝ) (k : ℝ × ℝ) (P : (Point → CVec) → Prop) : Prop :=
  ∃ ε > 0, ∀ ψ, IsWaveField F.domain k ψ → P ψ →
    ε * ∫ p in F.domain.unitCell, ‖gradientC ψ p‖ ^ 2 ≤ (waveEnergy F ν ψ (gradientC ψ) ψ (gradientC ψ)).re

/-- The energy form at `ν^*` controls the norm in the window, with the constant `ε`. -/
def ShearFlow.WinGap (k : ℝ × ℝ) (P : (Point → CVec) → Prop) (ε : ℝ) : Prop :=
  ∀ ψ, IsWaveField F.domain k ψ → P ψ →
    ε * ‖winOf F.domain 1 ψ (gradientC ψ)‖ ^ 2 ≤ winEnergy F 1 F.supViscosity (winOf F.domain 1 ψ (gradientC ψ))

variable {F}

theorem continuous_winEnergy (hF : F.Admissible) (L ν : ℝ) : Continuous (winEnergy F L ν) := by
  obtain ⟨T, hT⟩ := exists_winForm F hF L ν
  have e : winEnergy F L ν = fun W => (inner ℂ W (T W)).re := funext hT
  rw [e]
  exact Complex.continuous_re.comp (continuous_id.inner T.continuous)

/-- If only the zero field has energy zero, there is a gap. -/
theorem exists_winGap (hF : F.Admissible) (hk : F.domain.IsWavevector k) (h0 : k ≠ 0)
    (hdef : ∀ W ∈ (waveSpace F.domain 1 k).topologicalClosure, winEnergy F 1 F.supViscosity W = 0 → W = 0) :
    ∃ ε > 0, F.WinGap k (fun _ => True) ε := by
  obtain ⟨K, -, hK⟩ := exists_winEnergy_coercive F hF 1 F.supViscosity
  have hcl : IsClosed ((waveSpace F.domain 1 k).topologicalClosure : Set (WinPair F.domain 1)) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace (waveSpace F.domain 1 k).topologicalClosure := hcl.completeSpace_coe
  obtain ⟨B, hsymm, hself⟩ := exists_symm_form F hF 1 F.supViscosity (waveSpace F.domain 1 k).topologicalClosure
  have hnonneg : ∀ W ∈ (waveSpace F.domain 1 k).topologicalClosure, 0 ≤ winEnergy F 1 F.supViscosity W := fun W hW => by
    obtain ⟨w, G, hw, hv⟩ := exists_weak_of_mem one_pos hW
    rw [hv, hw.winEnergy_eq F hF one_pos]
    exact mul_nonneg (ratio_pos' F.domain one_pos).le (waveEnergy_nonneg F hF hk h0 hw)
  obtain ⟨M, hM, hest⟩ := gap_of_submodule _ hcl (WithLp.fstL 2 ℂ (Lp CVec 2 (F.domain.windowMeasure 1)) (Lp CMat 2 (F.domain.windowMeasure 1)))
    (fun x hx R hR => exists_subseq_fst one_pos hk hx hR) B hsymm (winEnergy F 1 F.supViscosity) hself hnonneg (supViscosity_pos F hF)
    (K := K + F.supViscosity) (fun W _ => coercive_fst F hK W) (ContinuousLinearMap.id ℂ _) (fun W hW hE => hdef W hW hE)
  refine ⟨M⁻¹, by positivity, fun ψ hψ _ => ?_⟩
  have h := hest _ (Submodule.le_topologicalClosure _ ⟨ψ, hψ, rfl⟩)
  rw [ContinuousLinearMap.id_apply] at h
  rw [inv_mul_le_iff₀ hM]
  exact h

/-- With a gap the number `n(k)` stays below `ν^*`. -/
theorem waveViscosity_le_of_winGap (hF : F.Admissible) {ε : ℝ} (hε : 0 < ε) (h : F.WinGap k (fun _ => True) ε) :
    F.waveViscosity k ≤ max (F.supViscosity - ε) 0 := by
  refine Real.sSup_le ?_ (le_max_right _ _)
  rintro r ⟨f, hf, hf0, rfl⟩
  refine le_trans ?_ (le_max_left _ _)
  obtain ⟨w, G, hw, h₁, h₂⟩ := exists_isWeakWave_of_mem hf
  have hr := ratio_pos' F.domain one_pos
  have hpos := norm_snd_pos_of_mem hf hf0
  obtain ⟨-, ψ, hψ, hlim⟩ := id hw
  have hle : ε * ‖winOf F.domain 1 w G‖ ^ 2 ≤ winEnergy F 1 F.supViscosity (winOf F.domain 1 w G) :=
    le_of_tendsto_of_tendsto' (((hlim 1).norm.pow 2).const_mul ε) (((continuous_winEnergy hF 1 _).tendsto _).comp (hlim 1))
      fun n => h _ (hψ n) trivial
  have hE := hw.winEnergy_eq F hF one_pos F.supViscosity
  rw [waveEnergy_self_re F hF _ h₁ h₂] at hE
  have hn : ‖(winOf F.domain 1 w G).snd‖ ^ 2 = F.domain.windowVol 1 / F.domain.turnVol * ‖f.snd‖ ^ 2 := by
    rw [(hw.norm_sq_winOf one_pos).2, (eq_pairOf h₁ h₂).2, norm_sq_pairOf_snd hw.isSquare_unit]
    rfl
  have hs : ‖(winOf F.domain 1 w G).snd‖ ^ 2 ≤ ‖winOf F.domain 1 w G‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_snd_le _ _) 2
  rw [hE] at hle
  rw [hn] at hs
  set r := F.domain.windowVol 1 / F.domain.turnVol
  have h3 : r * (ε * ‖f.snd‖ ^ 2) ≤ r * (F.supViscosity * ‖f.snd‖ ^ 2 + (F.waveProduction f.fst f.fst).re) := by
    refine le_trans ?_ hle
    nlinarith [mul_le_mul_of_nonneg_left hs hε.le]
  have h4 := le_of_mul_le_mul_left h3 hr
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem not_critical_of_winGap (hF : F.Admissible) {ε : ℝ} (hε : 0 < ε) (h : F.WinGap k (fun _ => True) ε) : k ∉ F.criticalWavevectors := by
  rintro ⟨-, -, he⟩
  have h1 := waveViscosity_le_of_winGap hF hε h
  have h2 := supViscosity_pos F hF
  rw [he] at h1
  rcases le_max_iff.1 h1 with h1 | h1 <;> linarith

/-- At a critical wavevector there is a field different from zero with energy zero. -/
theorem exists_energy_zero (hF : F.Admissible) (hk : k ∈ F.criticalWavevectors) :
    ∃ w G, IsWeakWave F.domain k w G ∧ winOf F.domain 1 w G ≠ 0 ∧ (waveEnergy F F.supViscosity w G w G).re = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ε, hε, hgap⟩ := exists_winGap hF hk.1 hk.2.1 fun W hW hE => by
    obtain ⟨w, G, hw, rfl⟩ := exists_weak_of_mem one_pos hW
    by_contra hne
    rw [hw.winEnergy_eq F hF one_pos] at hE
    exact hcon w G hw hne ((mul_eq_zero.1 hE).resolve_left (ratio_pos' F.domain one_pos).ne')
  exact not_critical_of_winGap hF hε hgap hk

theorem exists_winGap_of_not_critical (hF : F.Admissible) (hk : F.domain.IsWavevector k) (h0 : k ≠ 0) (hc : k ∉ F.criticalWavevectors) :
    ∃ ε > 0, F.WinGap k (fun _ => True) ε :=
  exists_winGap hF hk h0 fun W hW hE => by
    obtain ⟨w, G, hw, rfl⟩ := exists_weak_of_mem one_pos hW
    by_contra hne
    rw [hw.winEnergy_eq F hF one_pos] at hE
    exact hc (mem_criticalWavevectors_of_waveEnergy F hF hk h0 hw ((mul_eq_zero.1 hE).resolve_left (ratio_pos' F.domain one_pos).ne') hne)

/-- The gap of the paper's norm and the gap in the window. -/
theorem gapOn_iff (hF : F.Admissible) (P : (Point → CVec) → Prop) : F.GapOn F.supViscosity k P ↔ ∃ ε > 0, F.WinGap k P ε := by
  have hr := ratio_pos' F.domain one_pos
  have hE : ∀ ψ, IsWaveField F.domain k ψ → winEnergy F 1 F.supViscosity (winOf F.domain 1 ψ (gradientC ψ)) =
      F.domain.windowVol 1 / F.domain.turnVol * (waveEnergy F F.supViscosity ψ (gradientC ψ) ψ (gradientC ψ)).re :=
    fun ψ hψ => hψ.isWeakWave.winEnergy_eq F hF one_pos _
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε / 5, by positivity, fun ψ hψ hP => ?_⟩
    have h1 := h ψ hψ hP
    have h2 := (norm_sq_winOf_unit hψ one_pos).2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hψ.norm_winOf_le 1) 2
    have h4 : ‖winOf F.domain 1 ψ (gradientC ψ)‖ ^ 2 = ‖(winOf F.domain 1 ψ (gradientC ψ)).fst‖ ^ 2 +
      ‖(winOf F.domain 1 ψ (gradientC ψ)).snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
    rw [hE ψ hψ]
    rw [mul_pow] at h3
    have h5 : ‖winOf F.domain 1 ψ (gradientC ψ)‖ ^ 2 ≤ 5 * (F.domain.windowVol 1 / F.domain.turnVol * ∫ p in F.domain.unitCell, ‖gradientC ψ p‖ ^ 2) := by
      rw [← h2]; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ ε / 5 by positivity)
    have h7 := mul_le_mul_of_nonneg_left h1 hr.le
    linarith
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun ψ hψ hP => ?_⟩
    have h1 := h ψ hψ hP
    have h2 := (norm_sq_winOf_unit hψ one_pos).2
    have h3 : ‖(winOf F.domain 1 ψ (gradientC ψ)).snd‖ ^ 2 ≤ ‖winOf F.domain 1 ψ (gradientC ψ)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_snd_le _ _) 2
    rw [hE ψ hψ] at h1
    rw [h2] at h3
    refine le_of_mul_le_mul_left ?_ hr
    linarith [mul_le_mul_of_nonneg_left h3 hε.le]

/-- A gap at one wavevector is a gap, with a common constant, at all wavevectors near it. -/
theorem winGap_near (hF : F.Admissible) {k₀ : ℝ × ℝ} (hk₀ : F.domain.IsWavevector k₀) (h0 : k₀ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (h : F.WinGap k₀ (fun _ => True) ε) :
    ∃ r > 0, ∀ k, F.domain.IsWavevector k → dist k k₀ < r → F.WinGap k (fun _ => True) (ε / 8) := by
  obtain ⟨r, hr, K, hK, hnear⟩ := exists_near_wave F.domain one_pos hk₀ h0
  obtain ⟨Q, hQ0, hQ⟩ := exists_winEnergy_lipschitz F hF 1 F.supViscosity
  refine ⟨min r (min (1 / (2 * K)) (ε / (24 * (Q + 1) * K))), by positivity, fun k hk hdist ψ hψ _ => ?_⟩
  have hd1 : dist k k₀ < r := hdist.trans_le (min_le_left _ _)
  have hd2 : K * dist k k₀ ≤ 1 / 2 := by
    have := (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hd3 : 24 * (Q + 1) * (K * dist k k₀) ≤ ε := by
    have := (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨ψ', hψ', hclose⟩ := hnear k hk hd1 ψ hψ
  have hgap := h ψ' hψ' trivial
  set W := winOf F.domain 1 ψ (gradientC ψ)
  set W' := winOf F.domain 1 ψ' (gradientC ψ')
  set ρ := K * dist k k₀ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hW : 0 ≤ ‖W‖ := norm_nonneg _
  have hdiff1 : ‖W - W'‖ ≤ 1 / 2 * ‖W‖ := hclose.trans (mul_le_mul_of_nonneg_right hd2 hW)
  have hlow : 1 / 2 * ‖W‖ ≤ ‖W'‖ := by have := norm_sub_norm_le W W'; linarith
  have hup : ‖W'‖ ≤ 2 * ‖W‖ := by
    have := norm_sub_norm_le W' W
    rw [norm_sub_rev] at this
    linarith
  have h1 : (1 / 2 * ‖W‖) ^ 2 ≤ ‖W'‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
  have h2 := (abs_le.1 (hQ W W')).1
  have h3 : Q * (‖W‖ + ‖W'‖) * ‖W - W'‖ ≤ Q * (3 * ‖W‖) * (ρ * ‖W‖) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hQ0) hclose (norm_nonneg _) (by positivity)
  have h4 : 24 * Q * ρ ≤ ε := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖W‖)
  have h6 := mul_le_mul_of_nonneg_left h1 hε.le
  nlinarith [h2, h3, h5, h6, hgap]

end ShearStability
