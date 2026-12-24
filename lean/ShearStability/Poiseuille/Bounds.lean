-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Poiseuille.Gaps
public import ShearStability.Poiseuille.Data.Near0
public import ShearStability.Poiseuille.Data.Near1
public import ShearStability.Poiseuille.Data.Near2
public import ShearStability.Poiseuille.Data.Near3
public import ShearStability.Poiseuille.Data.Near4
public import ShearStability.Poiseuille.Data.Near5
public import ShearStability.Poiseuille.Data.Near6

/-!
# Plane Poiseuille flow: a lower bound for the least energy limit

The energy form is nonnegative at `ν = 2 / 99` for every wavevector `(0, b)` with `3/2 ≤ |b| ≤ 11/4`.
-/

@[expose] public section

namespace ShearStability.Poiseuille

open MeasureTheory Set Cert Couette
open scoped ContDiff ComplexConjugate Interval

theorem near_all {κ : ℝ} (h₁ : 3 / 2 ≤ κ) (h₂ : κ ≤ 11 / 4) {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) : 0 ≤ ∫ y in (-1 : ℝ)..1, lineDensAt (99 / 2) κ v e y := by
  rcases le_total κ (13/8) with h | h0
  · exact PoiData.near0_pos h₁ h hv he
  rcases le_total κ (7/4) with h | h1
  · exact PoiData.near1_pos h0 h hv he
  rcases le_total κ (29/16) with h | h2
  · exact PoiData.near2_pos h1 h hv he
  rcases le_total κ (15/8) with h | h3
  · exact PoiData.near3_pos h2 h hv he
  rcases le_total κ (61/32) with h | h4
  · exact PoiData.near4_pos h3 h hv he
  rcases le_total κ (31/16) with h | h5
  · exact PoiData.near5_pos h4 h hv he
  rcases le_total κ (125/64) with h | h6
  · exact PoiData.near6_pos h5 h hv he
  rcases le_total κ (63/32) with h | h7
  · exact PoiData.near7_pos h6 h hv he
  rcases le_total κ (127/64) with h | h8
  · exact PoiData.near8_pos h7 h hv he
  rcases le_total κ (2) with h | h9
  · exact PoiData.near9_pos h8 h hv he
  rcases le_total κ (129/64) with h | h10
  · exact PoiData.near10_pos h9 h hv he
  rcases le_total κ (65/32) with h | h11
  · exact PoiData.near11_pos h10 h hv he
  rcases le_total κ (131/64) with h | h12
  · exact PoiData.near12_pos h11 h hv he
  rcases le_total κ (33/16) with h | h13
  · exact PoiData.near13_pos h12 h hv he
  rcases le_total κ (133/64) with h | h14
  · exact PoiData.near14_pos h13 h hv he
  rcases le_total κ (67/32) with h | h15
  · exact PoiData.near15_pos h14 h hv he
  rcases le_total κ (135/64) with h | h16
  · exact PoiData.near16_pos h15 h hv he
  rcases le_total κ (17/8) with h | h17
  · exact PoiData.near17_pos h16 h hv he
  rcases le_total κ (69/32) with h | h18
  · exact PoiData.near18_pos h17 h hv he
  rcases le_total κ (35/16) with h | h19
  · exact PoiData.near19_pos h18 h hv he
  rcases le_total κ (9/4) with h | h20
  · exact PoiData.near20_pos h19 h hv he
  rcases le_total κ (19/8) with h | h21
  · exact PoiData.near21_pos h20 h hv he
  rcases le_total κ (5/2) with h | h22
  · exact PoiData.near22_pos h21 h hv he
  rcases le_total κ (21/8) with h | h23
  · exact PoiData.near23_pos h22 h hv he
  exact PoiData.near24_pos h23 h₂ hv he

theorem integral_lineAt {v e : ℝ → ℝ} (hv : IsReal2 v) (he : IsReal1 e) (r κ : ℝ) : ∫ y in (-1 : ℝ)..1, lineDensAt r κ v e y = rD κ v e + r * κ * rP v e := by
  obtain ⟨c0, c1, c2⟩ := hv.conts
  obtain ⟨d0, d1⟩ := he.conts
  rw [rD, rP, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop))]
  exact intervalIntegral.integral_congr fun y _ => by simp only [lineDensAt]; ring

theorem near_nonneg {f η : ℝ → ℂ} (hf : IsLineTest f) (hη : IsLineTest η) {b : ℝ} (h₁ : 3 / 2 ≤ |b|) (h₂ : |b| ≤ 11 / 4) :
    0 ≤ 2 / 99 * pairDiss (b ^ 2) f η + prodW 0 b f η := by
  obtain ⟨r1, r2⟩ := isReal2_part hf
  obtain ⟨q1, q2⟩ := isReal1_part hη
  have key : ∀ {F E : ℝ → ℝ}, IsReal2 F → IsReal1 E → 0 ≤ rD |b| F E + 99 / 2 * b * rP F E := fun hv he => by
    rcases le_total 0 b with hb | hb
    · have := near_all h₁ h₂ hv he
      rw [integral_lineAt hv he] at this
      rwa [abs_of_nonneg hb] at this ⊢
    · have := near_all h₁ h₂ hv he.neg
      rw [integral_lineAt hv he.neg, rD_neg, rP_neg] at this
      have e : |b| = -b := abs_of_nonpos hb
      calc (0 : ℝ) ≤ _ := this
        _ = _ := by rw [e]; ring
  have k1 := key r1 q1
  have k2 := key r2 q2
  rw [← sq_abs b, diss_split hf hη, prod_split hf hη]
  linarith

/-- The critical viscosity is at most `2 / 99`. -/
theorem supViscosity_le : flow.supViscosity ≤ 2 / 99 := by
  by_contra hcon
  obtain ⟨k, hk⟩ := criticalWavevectors_nonempty flow flow_admissible
  obtain ⟨h₁, h₂⟩ := snd_abs hk
  have hb := snd_ne_zero hk
  refine not_critical (by positivity) ?_ (mem_zero hk)
  rw [PairGap, zero_pow two_ne_zero, zero_add]
  exact ⟨_, sub_pos.2 (not_le.1 hcon), fun f η hf hη _ => by have := near_nonneg hf hη h₁.le h₂.le; linarith⟩

end ShearStability.Poiseuille
