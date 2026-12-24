-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.Poly

/-!
# The shift of the box with the streamwise period 2 π
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxB

noncomputable def h (y : ℝ) : ℝ := 107 / 250 * y - 389 / 500 * y ^ 3 + 109 / 250 * y ^ 5 - 43 / 500 * y ^ 7
theorem continuous_h : Continuous h := by unfold h; fun_prop

noncomputable def h₁ (y : ℝ) : ℝ := 107 / 250 - 1167 / 500 * y ^ 2 + 109 / 50 * y ^ 4 - 301 / 500 * y ^ 6
theorem continuous_h₁ : Continuous h₁ := by unfold h₁; fun_prop

noncomputable def h₂ (y : ℝ) : ℝ := -1167 / 250 * y + 218 / 25 * y ^ 3 - 903 / 250 * y ^ 5
theorem continuous_h₂ : Continuous h₂ := by unfold h₂; fun_prop

noncomputable def m₀ (y : ℝ) : ℝ := -4917 / 25000 * y + 17969 / 50000 * y ^ 3 - 631 / 3125 * y ^ 5 + 121 / 3125 * y ^ 7 + 1 / 2000 * y ^ 9
theorem continuous_m₀ : Continuous m₀ := by unfold m₀; fun_prop

noncomputable def m₁ (y : ℝ) : ℝ := -4917 / 25000 + 53907 / 50000 * y ^ 2 - 631 / 625 * y ^ 4 + 847 / 3125 * y ^ 6 + 9 / 2000 * y ^ 8
theorem continuous_m₁ : Continuous m₁ := by unfold m₁; fun_prop

noncomputable def m₂ (y : ℝ) : ℝ := 53907 / 25000 * y - 2524 / 625 * y ^ 3 + 5082 / 3125 * y ^ 5 + 9 / 250 * y ^ 7
theorem continuous_m₂ : Continuous m₂ := by unfold m₂; fun_prop

theorem hasDerivAt_h : ∀ y, HasDerivAt h (h₁ y) y :=
  hasDerivAt_of_pv [0, 107 / 250, 0, -389 / 500, 0, 109 / 250, 0, -43 / 500] (fun y => by simp only [h, pv]; ring) (fun y => by simp only [h₁, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem hasDerivAt_h₁ : ∀ y, HasDerivAt h₁ (h₂ y) y :=
  hasDerivAt_of_pv [107 / 250, 0, -1167 / 500, 0, 109 / 50, 0, -301 / 500] (fun y => by simp only [h₁, pv]; ring) (fun y => by simp only [h₂, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem hasDerivAt_m₀ : ∀ y, HasDerivAt m₀ (m₁ y) y :=
  hasDerivAt_of_pv [0, -4917 / 25000, 0, 17969 / 50000, 0, -631 / 3125, 0, 121 / 3125, 0, 1 / 2000, 0, 0] (fun y => by simp only [m₀, pv]; ring) (fun y => by simp only [m₁, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem hasDerivAt_m₁ : ∀ y, HasDerivAt m₁ (m₂ y) y :=
  hasDerivAt_of_pv [-4917 / 25000, 0, 53907 / 50000, 0, -631 / 625, 0, 847 / 3125, 0, 9 / 2000, 0, 0] (fun y => by simp only [m₁, pv]; ring) (fun y => by simp only [m₂, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem mean : ∀ m : ℝ → ℝ, ContDiff ℝ 1 m → ZeroNearWalls m →
    -(941319 / 500000000) ≤ ∫ y in (-1 : ℝ)..1, (25 / 591 * deriv m y ^ 2 + 25 / 591 * h₁ y * deriv m y - 6499 / 100000 / 2 * (m y + h y) ^ 2) := by
  intro m hm hz
  have key := mean_ge (ν := 25 / 591) (ℓ := 6499 / 100000) (c₀ := 2469697 / 39400000) (by norm_num) (by norm_num) (by norm_num) hasDerivAt_h hasDerivAt_h₁ continuous_h₂ hasDerivAt_m₀ hasDerivAt_m₁ continuous_m₂
    (by norm_num [m₀]) (by norm_num [m₀]) hm hz
  rw [integral_of_pv [-9478337 / 4925000000, 0, 474263847824033 / 24625000000000000, 0, -5215480628458543 / 73875000000000000, 0, 30496914615326699 / 295500000000000000, 0, -668491175138173 / 9234375000000000, 0, 1805891925852811 / 73875000000000000, 0, -149280878286107 / 49250000000000000, 0, -35264459023 / 384765625000000, 0, 1178534073 / 492500000000000, 0, -6499 / 800000000000, 0, 0, 0, 0] (fun y => by simp only [h, h₁, m₀, m₁, pv]; ring),
    integral_of_pv [0, 0, 1015562078001 / 242556250000000000000000, 0, -1993237757157 / 242556250000000000000000, 0, -14897806236599 / 970225000000000000000000, 0, 3932189435473 / 30319531250000000000000, 0, -53154102993911 / 242556250000000000000000, 0, -60985242349579 / 485112500000000000000000, 0, 1969153738547 / 1894970703125000000000, 0, -43277315427 / 24625000000000000000, 0, 42237001 / 40000000000000000, 0, 0, 0, 0] (fun y => by simp only [h, h₂, m₀, m₂, pv]; ring)] at key
  refine le_trans ?_ key
  norm_num [pint]

theorem integral_h₁_sq : ∫ y in (-1 : ℝ)..1, h₁ y ^ 2 = 115606202 / 703828125 := by
  rw [integral_of_pv [11449 / 62500, 0, -124869 / 62500, 0, 1828409 / 250000, 0, -334111 / 31250, 0, 945317 / 125000, 0, -32809 / 12500, 0, 90601 / 250000] (fun y => by simp only [h₁, pv]; ring)]
  norm_num [pint]

end ShearStability.Cert.BoxB
