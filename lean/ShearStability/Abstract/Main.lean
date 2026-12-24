-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Abstract.Functional
public import ShearStability.Abstract.Decay
public import ShearStability.Abstract.Ball
public import ShearStability.Abstract.GrowthForm
public import ShearStability.Abstract.Escape
public import ShearStability.Abstract.Spectrum

/-!
# Theorem 1 for an energy system
-/

@[expose] public section

namespace ShearStability.Abstract

open MeasureTheory Set Filter Topology

namespace EnergySystem

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V] (E : EnergySystem H V)

/-- The spectrum lies in the open left half plane. -/
def LinearlyStable (ν : ℝ) : Prop := ∀ z, ¬ E.IsRegular ν z → z.re < 0

/-- Above the critical viscosity the energy method applies. -/
theorem stable_above {ν : ℝ} (hν : E.nuE < ν) : E.Stable ν ∧ E.LinearlyStable ν := by
  obtain ⟨κ, hκ, h⟩ := E.energy_decay hν
  refine ⟨⟨fun ε hε => ⟨ε, hε, fun u w hu h0 t ht => ?_⟩, fun u w hu => ?_⟩, fun z hz => ?_⟩
  · have h1 := h u w hu t ht
    have h2 : Real.exp (-κ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h3 : ‖u t‖ ^ 2 ≤ ‖u 0‖ ^ 2 := h1.trans (mul_le_of_le_one_right (by positivity) h2)
    exact lt_of_le_of_lt (le_of_sq_le_sq h3 (norm_nonneg _)) h0
  · refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have h1 : Tendsto (fun t : ℝ => ‖u 0‖ ^ 2 * Real.exp (-κ * t)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => -κ * t) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul (‖u 0‖ ^ 2)
    have h3 : Tendsto (fun t => ‖u t‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun t => by positivity)
        ((eventually_ge_atTop 0).mono fun t ht => h u w hu t ht) h1
    have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h4
  · by_contra hre
    refine hz (E.isRegular_of_not_isEigenvalue (E.nuE_pos.trans hν) z fun he => hre ?_)
    exact he.re_neg_of_lt hν

/-- Without a neutral critical field the flow stays stable a little below the critical viscosity. -/
theorem stable_beyond (hno : ¬ E.HasNeutral) : ∃ δ > 0, δ < E.nuE ∧ ∀ ν, E.nuE - δ < ν →
    E.Stable ν ∧ E.LinearlyStable ν := by
  have hN := E.nuE_pos
  obtain ⟨Q, hQ, c, hc, δ₁, hδ₁, hrate⟩ := E.exists_decay_form hno
  obtain ⟨r, hr, κ, hκ, hsmall⟩ := E.small_data_decay Q hQ hc
  obtain ⟨δ₂, hδ₂, hball⟩ := E.eventually_small hr
  refine ⟨min (min δ₁ δ₂) (E.nuE / 2), by positivity, lt_of_le_of_lt (min_le_right _ _) (by linarith), fun ν hν => ?_⟩
  rcases lt_or_ge E.nuE ν with h | h
  · exact E.stable_above h
  have h1 : min (min δ₁ δ₂) (E.nuE / 2) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min δ₁ δ₂) (E.nuE / 2) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min δ₁ δ₂) (E.nuE / 2) ≤ E.nuE / 2 := min_le_right _ _
  have hν0 : 0 < ν := by linarith
  have hr' := hrate ν (abs_le.2 ⟨by linarith, by linarith⟩)
  have hs := hsmall ν hν0 hr'
  refine ⟨⟨fun ε hε => ⟨min r (ε / 2), by positivity, fun u w hu h0 t ht => ?_⟩, fun u w hu => ?_⟩, fun z hz => ?_⟩
  · have h4 := hs u w hu 0 hu.isGood_zero (h0.le.trans (min_le_left _ _)) t ht
    have h5 : Real.exp (-κ * (t - 0)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h6 : ‖u 0‖ < ε / 2 := h0.trans_le (min_le_right _ _)
    have h7 : ‖u t‖ ^ 2 ≤ 3 * ‖u 0‖ ^ 2 := h4.trans (mul_le_of_le_one_right (by positivity) h5)
    have h8 : ‖u 0‖ ^ 2 ≤ (ε / 2) ^ 2 := by gcongr
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by nlinarith)
  · obtain ⟨T, hT⟩ := hball ν (by linarith) h u w hu
    obtain ⟨t₀, ht₀, hgood⟩ := hu.exists_good (a := max T 0) (b := max T 0 + 1) (le_max_right _ _) (by linarith)
    have h4 := hs u w hu t₀ hgood (hT t₀ ((le_max_left _ _).trans ht₀.1.le))
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have h5 : Tendsto (fun t : ℝ => 3 * ‖u t₀‖ ^ 2 * Real.exp (-κ * (t - t₀))) atTop (𝓝 0) := by
      have h6 : Tendsto (fun t : ℝ => -κ * (t - t₀)) atTop atBot :=
        (tendsto_atTop_add_const_right _ (-t₀) tendsto_id).const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h6).const_mul (3 * ‖u t₀‖ ^ 2)
    have h7 : Tendsto (fun t => ‖u t‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun t => by positivity)
        ((eventually_ge_atTop t₀).mono fun t ht => h4 t ht) h5
    have h8 := (Real.continuous_sqrt.tendsto 0).comp h7
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h8
  · by_contra hre
    exact hz (E.isRegular_of_not_isEigenvalue hν0 z fun he => hre (he.re_neg Q hQ hc hr'))

/-- With a neutral critical field the flow is not linearly stable at the critical viscosity. -/
theorem not_linearlyStable (h : E.HasNeutral) : ¬ E.LinearlyStable E.nuE := by
  intro hs
  obtain ⟨z, hz, hre⟩ := h.exists_isEigenvalue
  exact (hs z (E.not_isRegular_of_isEigenvalue z hz)).ne hre

/-- With a neutral critical field the flow is unstable for every viscosity slightly below the critical one. -/
theorem unstable_below (h : E.HasNeutral)
    (existence : ∀ ν > 0, ∀ u₀ : H, ∃ u w, E.IsSolution ν u w ∧ u 0 = u₀) :
    ∃ δ > 0, ∀ ν, 0 < ν → E.nuE - δ < ν → ν < E.nuE → ¬ E.Stable ν := by
  obtain ⟨δ, hδ, hg⟩ := E.exists_growth_form h
  refine ⟨δ, hδ, fun ν hν h1 h2 hs => ?_⟩
  obtain ⟨Q, ⟨c, hc, hrate⟩, hpos⟩ := hg ν h1 h2
  exact E.not_lyapunovStable Q hc hrate hpos (existence ν hν) hs.1

end EnergySystem

end ShearStability.Abstract
