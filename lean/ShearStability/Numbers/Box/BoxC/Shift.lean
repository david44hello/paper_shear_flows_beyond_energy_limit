-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.Poly

/-!
# The shift of the box with the streamwise period 3 π
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxC

noncomputable def h (y : ℝ) : ℝ := 221 / 1000 * y - 203 / 500 * y ^ 3 + 241 / 1000 * y ^ 5 - 7 / 125 * y ^ 7
theorem continuous_h : Continuous h := by unfold h; fun_prop

noncomputable def h₁ (y : ℝ) : ℝ := 221 / 1000 - 609 / 500 * y ^ 2 + 241 / 200 * y ^ 4 - 49 / 125 * y ^ 6
theorem continuous_h₁ : Continuous h₁ := by unfold h₁; fun_prop

noncomputable def h₂ (y : ℝ) : ℝ := -609 / 250 * y + 241 / 50 * y ^ 3 - 294 / 125 * y ^ 5
theorem continuous_h₂ : Continuous h₂ := by unfold h₂; fun_prop

noncomputable def m₀ (y : ℝ) : ℝ := -133 / 1250 * y + 9799 / 50000 * y ^ 3 - 729 / 6250 * y ^ 5 + 2691 / 100000 * y ^ 7 + 3 / 20000 * y ^ 9
theorem continuous_m₀ : Continuous m₀ := by unfold m₀; fun_prop

noncomputable def m₁ (y : ℝ) : ℝ := -133 / 1250 + 29397 / 50000 * y ^ 2 - 729 / 1250 * y ^ 4 + 18837 / 100000 * y ^ 6 + 27 / 20000 * y ^ 8
theorem continuous_m₁ : Continuous m₁ := by unfold m₁; fun_prop

noncomputable def m₂ (y : ℝ) : ℝ := 29397 / 25000 * y - 1458 / 625 * y ^ 3 + 56511 / 50000 * y ^ 5 + 27 / 2500 * y ^ 7
theorem continuous_m₂ : Continuous m₂ := by unfold m₂; fun_prop

theorem hasDerivAt_h : ∀ y, HasDerivAt h (h₁ y) y :=
  hasDerivAt_of_pv [0, 221 / 1000, 0, -203 / 500, 0, 241 / 1000, 0, -7 / 125] (fun y => by simp only [h, pv]; ring) (fun y => by simp only [h₁, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem hasDerivAt_h₁ : ∀ y, HasDerivAt h₁ (h₂ y) y :=
  hasDerivAt_of_pv [221 / 1000, 0, -609 / 500, 0, 241 / 200, 0, -49 / 125] (fun y => by simp only [h₁, pv]; ring) (fun y => by simp only [h₂, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem hasDerivAt_m₀ : ∀ y, HasDerivAt m₀ (m₁ y) y :=
  hasDerivAt_of_pv [0, -133 / 1250, 0, 9799 / 50000, 0, -729 / 6250, 0, 2691 / 100000, 0, 3 / 20000, 0, 0] (fun y => by simp only [m₀, pv]; ring) (fun y => by simp only [m₁, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem hasDerivAt_m₁ : ∀ y, HasDerivAt m₁ (m₂ y) y :=
  hasDerivAt_of_pv [-133 / 1250, 0, 29397 / 50000, 0, -729 / 1250, 0, 18837 / 100000, 0, 27 / 20000, 0, 0] (fun y => by simp only [m₁, pv]; ring) (fun y => by simp only [m₂, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem mean : ∀ m : ℝ → ℝ, ContDiff ℝ 1 m → ZeroNearWalls m →
    -(514983 / 1000000000) ≤ ∫ y in (-1 : ℝ)..1, (25 / 552 * deriv m y ^ 2 + 25 / 552 * h₁ y * deriv m y - 833 / 25000 / 2 * (m y + h y) ^ 2) := by
  intro m hm hz
  have key := mean_ge (ν := 25 / 552) (ℓ := 833 / 25000) (c₀ := 196057 / 2300000) (by norm_num) (by norm_num) (by norm_num) hasDerivAt_h hasDerivAt_h₁ continuous_h₂ hasDerivAt_m₀ hasDerivAt_m₁ continuous_m₂
    (by norm_num [m₀]) (by norm_num [m₀]) hm hz
  rw [integral_of_pv [-25403 / 46000000, 0, 21091347383 / 3593750000000, 0, -18973614812233 / 862500000000000, 0, 292802771984713 / 8625000000000000, 0, -37718845008273 / 1437500000000000, 0, 29379192581103 / 2875000000000000, 0, -9276297851839 / 5750000000000000, 0, -180006368899 / 11500000000000000, 0, 65530617 / 287500000000000, 0, -7497 / 20000000000000, 0, 0, 0, 0] (fun y => by simp only [h, h₁, m₀, m₁, pv]; ring),
    integral_of_pv [0, 0, 87553449 / 8265625000000000000, 0, -1375407263 / 41328125000000000000, 0, 46097619649 / 7439062500000000000000, 0, 111333788471 / 1239843750000000000000, 0, -123800619631 / 2479687500000000000000, 0, -87738112987 / 826562500000000000000, 0, 165479548441 / 3306250000000000000000, 0, 1290656031 / 14375000000000000000, 0, 6245001 / 250000000000000000, 0, 0, 0, 0] (fun y => by simp only [h, h₂, m₀, m₂, pv]; ring)] at key
  refine le_trans ?_ key
  norm_num [pint]

theorem integral_h₁_sq : ∫ y in (-1 : ℝ)..1, h₁ y ^ 2 = 4403534 / 100546875 := by
  rw [integral_of_pv [48841 / 1000000, 0, -134589 / 250000, 0, 1008067 / 500000, 0, -777161 / 250000, 0, 2406937 / 1000000, 0, -11809 / 12500, 0, 2401 / 15625] (fun y => by simp only [h₁, pv]; ring)]
  norm_num [pint]

end ShearStability.Cert.BoxC
