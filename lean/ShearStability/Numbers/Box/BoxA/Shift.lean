-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.Poly

/-!
# The shift of the box with the streamwise period 7 / 4 π
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxA

noncomputable def h (y : ℝ) : ℝ := 239 / 500 * y - 33 / 40 * y ^ 3 + 219 / 500 * y ^ 5 - 91 / 1000 * y ^ 7
theorem continuous_h : Continuous h := by unfold h; fun_prop

noncomputable def h₁ (y : ℝ) : ℝ := 239 / 500 - 99 / 40 * y ^ 2 + 219 / 100 * y ^ 4 - 637 / 1000 * y ^ 6
theorem continuous_h₁ : Continuous h₁ := by unfold h₁; fun_prop

noncomputable def h₂ (y : ℝ) : ℝ := -99 / 20 * y + 219 / 25 * y ^ 3 - 1911 / 500 * y ^ 5
theorem continuous_h₂ : Continuous h₂ := by unfold h₂; fun_prop

noncomputable def m₀ (y : ℝ) : ℝ := -10799 / 50000 * y + 187 / 500 * y ^ 3 - 2489 / 12500 * y ^ 5 + 4049 / 100000 * y ^ 7 + 61 / 100000 * y ^ 9
theorem continuous_m₀ : Continuous m₀ := by unfold m₀; fun_prop

noncomputable def m₁ (y : ℝ) : ℝ := -10799 / 50000 + 561 / 500 * y ^ 2 - 2489 / 2500 * y ^ 4 + 28343 / 100000 * y ^ 6 + 549 / 100000 * y ^ 8
theorem continuous_m₁ : Continuous m₁ := by unfold m₁; fun_prop

noncomputable def m₂ (y : ℝ) : ℝ := 561 / 250 * y - 2489 / 625 * y ^ 3 + 85029 / 50000 * y ^ 5 + 549 / 12500 * y ^ 7
theorem continuous_m₂ : Continuous m₂ := by unfold m₂; fun_prop

theorem hasDerivAt_h : ∀ y, HasDerivAt h (h₁ y) y :=
  hasDerivAt_of_pv [0, 239 / 500, 0, -33 / 40, 0, 219 / 500, 0, -91 / 1000] (fun y => by simp only [h, pv]; ring) (fun y => by simp only [h₁, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem hasDerivAt_h₁ : ∀ y, HasDerivAt h₁ (h₂ y) y :=
  hasDerivAt_of_pv [239 / 500, 0, -99 / 40, 0, 219 / 100, 0, -637 / 1000] (fun y => by simp only [h₁, pv]; ring) (fun y => by simp only [h₂, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem hasDerivAt_m₀ : ∀ y, HasDerivAt m₀ (m₁ y) y :=
  hasDerivAt_of_pv [0, -10799 / 50000, 0, 187 / 500, 0, -2489 / 12500, 0, 4049 / 100000, 0, 61 / 100000, 0, 0] (fun y => by simp only [m₀, pv]; ring) (fun y => by simp only [m₁, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem hasDerivAt_m₁ : ∀ y, HasDerivAt m₁ (m₂ y) y :=
  hasDerivAt_of_pv [-10799 / 50000, 0, 561 / 500, 0, -2489 / 2500, 0, 28343 / 100000, 0, 549 / 100000, 0, 0] (fun y => by simp only [m₁, pv]; ring) (fun y => by simp only [m₂, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem mean : ∀ m : ℝ → ℝ, ContDiff ℝ 1 m → ZeroNearWalls m →
    -(2462529 / 1000000000) ≤ ∫ y in (-1 : ℝ)..1, (50 / 1213 * deriv m y ^ 2 + 50 / 1213 * h₁ y * deriv m y - 7267 / 100000 / 2 * (m y + h y) ^ 2) := by
  intro m hm hz
  have key := mean_ge (ν := 50 / 1213) (ℓ := 7267 / 100000) (c₀ := 13685129 / 242600000) (by norm_num) (by norm_num) (by norm_num) hasDerivAt_h hasDerivAt_h₁ continuous_h₂ hasDerivAt_m₀ hasDerivAt_m₁ continuous_m₂
    (by norm_num [m₀]) (by norm_num [m₀]) hm hz
  rw [integral_of_pv [-141477699 / 60650000000, 0, 13142233529254929 / 606500000000000000, 0, -457141791138079 / 6065000000000000, 0, 15925935664003813 / 151625000000000000, 0, -43895302123269079 / 606500000000000000, 0, 14963291720421763 / 606500000000000000, 0, -967052204897763 / 303250000000000000, 0, -289086642580127 / 2426000000000000000, 0, 4222963718681 / 1213000000000000000, 0, -27040507 / 2000000000000000, 0, 0, 0, 0] (fun y => by simp only [h, h₁, m₀, m₁, pv]; ring),
    integral_of_pv [0, 0, 268141574750841 / 36784225000000000000000000, 0, -8075820427191 / 367842250000000000000000, 0, -460567527603123 / 9196056250000000000000000, 0, 13579026789673809 / 36784225000000000000000000, 0, -18098924436437573 / 36784225000000000000000000, 0, -15962520132216427 / 18392112500000000000000000, 0, 525634741186668617 / 147136900000000000000000000, 0, -267706968654827 / 60650000000000000000000, 0, 196503364369 / 100000000000000000000, 0, 0, 0, 0] (fun y => by simp only [h, h₂, m₀, m₂, pv]; ring)] at key
  refine le_trans ?_ key
  norm_num [pint]

theorem integral_h₁_sq : ∫ y in (-1 : ℝ)..1, h₁ y ^ 2 = 523693 / 2406250 := by
  rw [integral_of_pv [57121 / 250000, 0, -23661 / 10000, 0, 1643853 / 200000, 0, -178898 / 15625, 0, 31797 / 4000, 0, -139503 / 50000, 0, 405769 / 1000000] (fun y => by simp only [h₁, pv]; ring)]
  norm_num [pint]

end ShearStability.Cert.BoxA
