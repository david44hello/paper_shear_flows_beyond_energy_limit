-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Couette.Finite
public import ShearStability.Couette.Trial
public import ShearStability.Couette.Reduction
public import ShearStability.Numbers.EnergyBound
public import ShearStability.Numbers.RollField
public import ShearStability.Periods.Attained
public import ShearStability.Periods.Least

/-!
# The condition (H) for plane Couette flow
-/

@[expose] public section

namespace ShearStability

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

namespace Couette

/-- The energy form is coercive on the pairs with the wavevector `(a, b)` that satisfy the condition `P`. -/
def PairGap (ν a b : ℝ) (P : (ℝ → ℂ) → Prop) : Prop :=
  ∃ ε > 0, ∀ v η, IsLineTest v → IsLineTest η → P v →
    ε * pairDiss (a ^ 2 + b ^ 2) v η ≤ ν * pairDiss (a ^ 2 + b ^ 2) v η + pairProd a b v η

/-- Plane Couette flow in the box of side one. -/
private noncomputable abbrev flow : ShearFlow := couette 1 1 0

private theorem flow_admissible : flow.Admissible := Roll.admissible_couette one_pos one_pos 0

/-- The energy form of a field in Couette flow. -/
private theorem waveEnergy_flow {k : ℝ × ℝ} {φ : Point → CVec} (hφ : IsWaveField flow.domain k φ) (ν : ℝ) :
    (waveEnergy flow ν φ (gradientC φ) φ (gradientC φ)).re =
      ν * (∫ p in flow.domain.unitCell, ‖gradientC φ p‖ ^ 2) + ∫ p in flow.domain.unitCell, (φ p 0 * conj (φ p 1)).re := by
  have hsq := hφ.isSquare_unit
  rw [waveEnergy_self_re flow flow_admissible ν (pairOf_fst_ae hsq) (pairOf_snd_ae hsq), norm_sq_pairOf_snd hsq,
    ShearFlow.waveProduction_self_re flow flow_admissible]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [pairOf_fst_ae hsq] with p hp
  have hbase : flow.base = fun p : Point => p.2.1 := rfl
  have hd : ∀ j, partialD j flow.base p = (axis j).2.1 := fun j => by
    rw [hbase, partialD]
    have h : HasFDerivAt (fun p : Point => p.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    rw [h.fderiv]
    rfl
  rw [ShearFlow.productionC, hp, Fin.sum_univ_three, hd, hd, hd]
  simp [axis]

/-- A gap for the pairs is a gap for the fields. -/
private theorem gapOn_of_pairGap {ν a b : ℝ} (h0 : a ^ 2 + b ^ 2 ≠ 0) {P : (ℝ → ℂ) → Prop} (h : PairGap ν a b P) :
    flow.GapOn ν (a, b) fun φ => P fun y => φ (0, y, 0) 1 := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun φ hφ hP => ?_⟩
  obtain ⟨hv, η, hη, h1, h2⟩ := exists_pair (C := flow.domain) (fun h => h) h0 hφ
  have h3 := h _ η hv hη hP
  rw [← h1, ← h2] at h3
  rw [waveEnergy_flow hφ]
  have hs : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) h0.symm
  refine le_of_mul_le_mul_left ?_ hs
  linarith

private theorem supViscosity_ge : 1 / 20.7315 ≤ flow.supViscosity := by
  obtain ⟨h1, h2⟩ := couette_energyLimit_lt 1 one_pos
  have h3 := criticalViscosity_le_supViscosity flow flow_admissible (.channel 1 (1.2 * Real.pi)) ⟨one_pos, by positivity⟩ Iff.rfl
  refine le_trans ?_ h3
  change 1 / 20.7315 ≤ (couette 1 (1.2 * Real.pi) 0).criticalViscosity
  rw [ShearFlow.energyLimit] at h1 h2
  have h4 := one_div_pos.1 h1
  rw [div_lt_iff₀ h4] at h2
  rw [div_le_iff₀ (by norm_num)]
  linarith

private theorem pairForm_nonneg_flow : ∀ b ≠ 0, ∀ v η, IsLineTest v → IsLineTest η →
    0 ≤ flow.supViscosity * pairDiss (b ^ 2) v η + pairProd 0 b v η := fun b hb v η hv hη => by
  obtain ⟨φ, hφ, h1, h2⟩ := exists_waveField (C := flow.domain) (fun h => h) hb hv hη
  have h := waveEnergy_nonneg flow flow_admissible (k := (0, b)) (fun h => h.elim) (fun h => hb (congrArg Prod.snd h)) hφ.isWeakWave
  rw [waveEnergy_flow hφ] at h
  rw [← h1, ← h2]
  have := mul_nonneg (sq_nonneg b) h
  linarith

private theorem not_critical {a b : ℝ} (h0 : a ^ 2 + b ^ 2 ≠ 0) (h : PairGap flow.supViscosity a b fun _ => True) : (a, b) ∉ flow.criticalWavevectors := by
  rw [mem_criticalWavevectors_iff flow flow_admissible (fun h => h.elim), not_not]
  · exact gapOn_of_pairGap h0 h
  · intro h
    rw [Prod.mk_eq_zero] at h
    exact h0 (by rw [h.1, h.2]; ring)

private theorem pairGap_zero {ν b : ℝ} {P : (ℝ → ℂ) → Prop} (h : ∃ ε > 0, ∀ v η, IsLineTest v → IsLineTest η → P v →
    ε * pairDiss (b ^ 2) v η ≤ ν * pairDiss (b ^ 2) v η + pairProd 0 b v η) : PairGap ν 0 b P := by
  rw [PairGap, zero_pow two_ne_zero, zero_add]
  exact h

/-- Critical wavevectors have `a = 0`. -/
private theorem fst_eq_zero {k : ℝ × ℝ} (hk : k ∈ flow.criticalWavevectors) : k.1 = 0 := by
  by_contra ha
  obtain ⟨ε, hε, h⟩ := exists_gap_oblique supViscosity_ge pairForm_nonneg_flow ha k.2
  exact not_critical (by positivity) ⟨ε, hε, fun v η hv hη _ => h v η hv hη⟩ hk

private theorem snd_ne_zero {k : ℝ × ℝ} (hk : k ∈ flow.criticalWavevectors) : k.2 ≠ 0 := fun h => hk.2.1 (Prod.ext (fst_eq_zero hk) h)

private theorem snd_sq {k : ℝ × ℝ} (hk : k ∈ flow.criticalWavevectors) : 1.3 < k.2 ^ 2 ∧ k.2 ^ 2 < 4.3 := by
  by_contra hcon
  have hs : k.2 ^ 2 ≤ 1.3 ∨ 4.3 ≤ k.2 ^ 2 := by
    by_contra h
    push Not at h
    exact hcon h
  obtain ⟨ε, hε, h⟩ := exists_gap_far supViscosity_ge hs
  have hb := snd_ne_zero hk
  have hk' : (0, k.2) ∈ flow.criticalWavevectors := by rwa [← fst_eq_zero hk]
  exact not_critical (by positivity) (pairGap_zero ⟨ε, hε, fun v η hv hη _ => h v η hv hη⟩) hk'

theorem IsLineTest.neg {v : ℝ → ℂ} (hv : IsLineTest v) : IsLineTest (-v) :=
  ⟨hv.smooth.neg, by obtain ⟨ρ, hρ, h⟩ := hv.zero_near_walls; exact ⟨ρ, hρ, fun y hy => by rw [Pi.neg_apply, h y hy, neg_zero]⟩⟩

private theorem gap_neg {ν b : ℝ} (h : ∃ ε > 0, ∀ v η, IsLineTest v → IsLineTest η → ε * pairDiss ((-b) ^ 2) v η ≤ ν * pairDiss ((-b) ^ 2) v η + pairProd 0 (-b) v η) :
    ∃ ε > 0, ∀ v η, IsLineTest v → IsLineTest η → ε * pairDiss (b ^ 2) v η ≤ ν * pairDiss (b ^ 2) v η + pairProd 0 b v η := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun v η hv hη => ?_⟩
  have h1 := h v (-η) hv hη.neg
  have e1 : sqNorm (-η) = sqNorm η := by simp only [sqNorm, Pi.neg_apply, norm_neg]
  have e2 : sqNorm (deriv (-η)) = sqNorm (deriv η) := by
    rw [show deriv (-η) = -deriv η from funext fun y => deriv.fun_neg]
    simp only [sqNorm, Pi.neg_apply, norm_neg]
  have e3 : pairDiss ((-b) ^ 2) v (-η) = pairDiss (b ^ 2) v η := by rw [pairDiss, pairDiss, e1, e2, neg_sq]
  have e4 : pairProd 0 (-b) v (-η) = pairProd 0 b v η := by
    simp only [pairProd, Pi.neg_apply]
    refine intervalIntegral.integral_congr fun y _ => ?_
    push_cast
    ring_nf
  rwa [e3, e4] at h1

private theorem finite_flow : flow.criticalWavevectors.Finite := by
  have hS := finite_critical supViscosity_ge pairForm_nonneg_flow
  refine ((hS.image fun b => ((0 : ℝ), b)).union (hS.image fun b => ((0 : ℝ), -b))).subset fun k hk => ?_
  have hb := snd_ne_zero hk
  have hk' : (0, k.2) ∈ flow.criticalWavevectors := by rwa [← fst_eq_zero hk]
  have hno : ¬ ∃ ε > 0, ∀ v η, IsLineTest v → IsLineTest η →
      ε * pairDiss (k.2 ^ 2) v η ≤ flow.supViscosity * pairDiss (k.2 ^ 2) v η + pairProd 0 k.2 v η := fun ⟨ε, hε, h⟩ =>
    not_critical (by positivity) (pairGap_zero ⟨ε, hε, fun v η hv hη _ => h v η hv hη⟩) hk'
  rcases lt_or_gt_of_ne hb with h | h
  · exact Or.inr ⟨-k.2, ⟨by linarith, fun hc => hno (gap_neg hc)⟩, Prod.ext (fst_eq_zero hk).symm (neg_neg _)⟩
  · exact Or.inl ⟨k.2, ⟨h, hno⟩, Prod.ext (fst_eq_zero hk).symm rfl⟩

/-- The normal velocity in the middle of the channel. -/
private noncomputable def middle : (Point → CVec) →ₗ[ℂ] ℂ where
  toFun φ := φ (0, 0, 0) 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem hypothesis_flow : flow.HypothesisH1 := by
  refine ⟨criticalWavevectors_nonempty flow flow_admissible, finite_flow, fun k hk => ?_⟩
  · refine simple_of_gap flow flow_admissible hk middle ?_
    have hb := snd_ne_zero hk
    have h := gapOn_of_pairGap (by positivity) (pairGap_zero (exists_gap_node supViscosity_ge k.2))
    have h' : flow.GapOn flow.supViscosity (0, k.2) fun ψ => middle ψ = 0 := h
    rwa [← show k = (0, k.2) from Prod.ext (fst_eq_zero hk) rfl] at h'

/-! ## All boxes -/

private theorem isWaveField_channel (Lx Lz : ℝ) (k : ℝ × ℝ) (φ : Point → CVec) :
    IsWaveField (.channel Lx Lz) k φ ↔ IsWaveField (.channel 1 1) k φ :=
  ⟨fun h => ⟨h.smooth, h.wavevector, h.divergence_eq_zero, h.zero_near_walls⟩, fun h => ⟨h.smooth, h.wavevector, h.divergence_eq_zero, h.zero_near_walls⟩⟩

private theorem spaceVk_channel (Lx Lz : ℝ) (k : ℝ × ℝ) :
    (spaceVk (.channel Lx Lz) k : Submodule ℂ (WavePair (.channel 1 1))) = spaceVk (.channel 1 1) k := by
  have h : {w : WavePair (.channel 1 1) | ∃ φ, IsWaveField (.channel Lx Lz) k φ ∧ w.fst =ᵐ[(Domain.channel 1 1).unitMeasure] φ ∧
      w.snd =ᵐ[(Domain.channel 1 1).unitMeasure] gradientC φ} = {w | ∃ φ, IsWaveField (.channel 1 1) k φ ∧
        w.fst =ᵐ[(Domain.channel 1 1).unitMeasure] φ ∧ w.snd =ᵐ[(Domain.channel 1 1).unitMeasure] gradientC φ} := by
    simp only [isWaveField_channel Lx Lz]
  change (Submodule.span ℂ {w : WavePair (.channel 1 1) | ∃ φ, IsWaveField (.channel Lx Lz) k φ ∧
    w.fst =ᵐ[(Domain.channel 1 1).unitMeasure] φ ∧ w.snd =ᵐ[(Domain.channel 1 1).unitMeasure] gradientC φ}).topologicalClosure = _
  rw [h]
  rfl

private theorem waveViscosity_channel (Lx Lz q : ℝ) (k : ℝ × ℝ) : (couette Lx Lz q).waveViscosity k = flow.waveViscosity k := by
  change sSup {r | ∃ w ∈ (spaceVk (.channel Lx Lz) k : Submodule ℂ (WavePair (.channel 1 1))), w ≠ 0 ∧ r = -(flow.waveProduction w.fst w.fst).re / ‖w.snd‖ ^ 2} = _
  rw [spaceVk_channel]
  rfl

private theorem supViscosity_channel (Lx Lz q : ℝ) : (couette Lx Lz q).supViscosity = flow.supViscosity := by
  rw [ShearFlow.supViscosity, ShearFlow.supViscosity]
  simp only [waveViscosity_channel]
  rfl

private theorem criticalWavevectors_channel (Lx Lz q : ℝ) : (couette Lx Lz q).criticalWavevectors = flow.criticalWavevectors := by
  rw [ShearFlow.criticalWavevectors, ShearFlow.criticalWavevectors]
  simp only [waveViscosity_channel, supViscosity_channel]
  rfl

private theorem hypothesis_channel (Lx Lz q : ℝ) : (couette Lx Lz q).HypothesisH1 := by
  obtain ⟨h1, h2, h3⟩ := hypothesis_flow
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · rwa [criticalWavevectors_channel]
  · rwa [criticalWavevectors_channel]
  · rw [criticalWavevectors_channel] at hk
    have h := h3 k hk
    rw [← supViscosity_channel Lx Lz q, 
      ← show (spaceVk (.channel Lx Lz) k : Submodule ℂ (WavePair (.channel 1 1))) = spaceVk flow.domain k from spaceVk_channel Lx Lz k] at h
    exact h

/-! ## An upper bound for the critical viscosity -/

private theorem supViscosity_flow_lt : flow.supViscosity < 0.0514 := by
  by_contra hcon
  have hcon' := not_lt.1 hcon
  obtain ⟨k, hk⟩ := criticalWavevectors_nonempty flow flow_admissible
  have hb := snd_ne_zero hk
  have hk' : (0, k.2) ∈ flow.criticalWavevectors := by rwa [← fst_eq_zero hk]
  refine not_critical (by positivity) (pairGap_zero ⟨0.0001, by norm_num, fun v η hv hη _ => ?_⟩) hk'
  have h := pairProd_sq_le hv hη k.2
  have hN : ∀ w : ℝ → ℂ, 0 ≤ sqNorm w := fun w => by
    unfold sqNorm
    exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ => by positivity
  have hD : 0 ≤ pairDiss (k.2 ^ 2) v η := by
    have a1 := hN (deriv (deriv v))
    have a2 := hN (deriv v)
    have a3 := hN v
    have a4 := hN (deriv η)
    have a5 := hN η
    unfold pairDiss
    positivity
  have hs : 0 ≤ k.2 ^ 2 := sq_nonneg _
  rw [show k.2 ^ 4 = (k.2 ^ 2) ^ 2 by ring] at h
  generalize k.2 ^ 2 = s at h hD hs ⊢
  generalize pairDiss s v η = D at h hD ⊢
  generalize pairProd 0 k.2 v η = P at h ⊢
  have hc : s ≤ 0.0513 ^ 2 * (4 * (2.4649 + s) * (29.4 + 2 * 2.4649 * s + s ^ 2)) := by
    nlinarith [mul_nonneg hs (sq_nonneg (s - 2.42)), sq_nonneg (s - 2.42)]
  have hX : 0 < 4 * (2.4649 + s) * (29.4 + 2 * 2.4649 * s + s ^ 2) := by positivity
  have h1 : P ^ 2 ≤ (0.0513 * D) ^ 2 := by
    refine le_of_mul_le_mul_left (h.trans ?_) hX
    have := mul_le_mul_of_nonneg_right hc (sq_nonneg D)
    linarith
  have h2 := (abs_le_of_sq_le_sq' h1 (by positivity)).1
  have h3 := mul_le_mul_of_nonneg_right hcon' hD
  linarith

/-- The critical viscosity of plane Couette flow is below `0.0514` in every box. -/
theorem criticalViscosity_couette_lt {Lx Lz : ℝ} (hLx : 0 < Lx) (hLz : 0 < Lz) : (couette Lx Lz 0).criticalViscosity < 0.0514 :=
  (criticalViscosity_le_supViscosity flow flow_admissible (.channel Lx Lz) ⟨hLx, hLz⟩ Iff.rfl).trans_lt supViscosity_flow_lt

/-! ## The bounds `20.66 < R^* < 20.67` -/

private theorem supViscosity_flow_le : flow.supViscosity ≤ 256 / 5289 := by
  by_contra hcon
  obtain ⟨k, hk⟩ := criticalWavevectors_nonempty flow flow_admissible
  obtain ⟨h₁, h₂⟩ := snd_sq hk
  have hb := snd_ne_zero hk
  have hk' : (0, k.2) ∈ flow.criticalWavevectors := by rwa [← fst_eq_zero hk]
  have g₁ : 145 / 128 ≤ |k.2| := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.1 h) (abs_nonneg _) two_ne_zero
    rw [sq_abs] at this
    norm_num at this h₁
    linarith
  have g₂ : |k.2| ≤ 133 / 64 := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.1 h) (by norm_num) two_ne_zero
    rw [sq_abs] at this
    norm_num at this h₂
    linarith
  exact not_critical (by positivity) (pairGap_zero ⟨_, sub_pos.2 (not_le.1 hcon), fun v η hv hη _ => by have := near_nonneg hv hη g₁ g₂; linarith⟩) hk'

private theorem lt_supViscosity_flow : 1 / 20.67 < flow.supViscosity := by
  by_contra hcon
  obtain ⟨f, η, hf, hη, h⟩ := exists_negative_pair
  have h1 := pairForm_nonneg_flow (39 / 25) (by norm_num) f η hf hη
  have h0 : 0 ≤ pairDiss ((39 / 25) ^ 2) f η := by rw [Poiseuille.diss_split hf hη]; exact add_nonneg (Poiseuille.rD_nonneg _ _ _) (Poiseuille.rD_nonneg _ _ _)
  have h2 := mul_le_mul_of_nonneg_right (not_lt.1 hcon) h0
  generalize pairDiss ((39 / 25) ^ 2) f η = D at h h1 h2
  generalize pairProd 0 (39 / 25) f η = P at h h1
  generalize flow.supViscosity = s at h1 h2
  linarith

theorem numbers_channel (Lx Lz q : ℝ) :
    20.66 < (couette Lx Lz q).leastEnergyLimit ∧ (couette Lx Lz q).leastEnergyLimit < 20.67 ∧ ∀ k ∈ (couette Lx Lz q).criticalWavevectors, k.1 = 0 := by
  have h1 := lt_supViscosity_flow
  have h2 := supViscosity_flow_le
  have h0 : 0 < flow.supViscosity := lt_trans (by norm_num) h1
  rw [ShearFlow.leastEnergyLimit, supViscosity_channel, criticalWavevectors_channel]
  refine ⟨?_, ?_, fun k hk => fst_eq_zero hk⟩
  · rw [lt_div_iff₀ h0]; linarith
  · rw [div_lt_iff₀ h0]; rw [div_lt_iff₀ (by norm_num)] at h1; linarith

end Couette

/-- **Proposition 1**, plane Couette flow. -/
theorem prop_H1_couette_proof (Lx Lz q : ℝ) : (couette Lx Lz q).HypothesisH1 :=
  Couette.hypothesis_channel Lx Lz q

theorem prop_H1_couette_numbers_proof (Lx Lz q : ℝ) :
    20.66 < (couette Lx Lz q).leastEnergyLimit ∧ (couette Lx Lz q).leastEnergyLimit < 20.67 ∧ ∀ k ∈ (couette Lx Lz q).criticalWavevectors, k.1 = 0 :=
  Couette.numbers_channel Lx Lz q

end ShearStability
