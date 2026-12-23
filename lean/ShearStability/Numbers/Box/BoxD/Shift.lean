-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.Poly

/-!
# The shift of the box with the streamwise period 4 π
-/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace ShearStability.Cert.BoxD

noncomputable def h (y : ℝ) : ℝ := 81 / 500 * y - 319 / 1000 * y ^ 3 + 109 / 500 * y ^ 5 - 61 / 1000 * y ^ 7
theorem continuous_h : Continuous h := by unfold h; fun_prop

noncomputable def h₁ (y : ℝ) : ℝ := 81 / 500 - 957 / 1000 * y ^ 2 + 109 / 100 * y ^ 4 - 427 / 1000 * y ^ 6
theorem continuous_h₁ : Continuous h₁ := by unfold h₁; fun_prop

noncomputable def h₂ (y : ℝ) : ℝ := -957 / 500 * y + 109 / 25 * y ^ 3 - 1281 / 500 * y ^ 5
theorem continuous_h₂ : Continuous h₂ := by unfold h₂; fun_prop

noncomputable def m₀ (y : ℝ) : ℝ := -1967 / 25000 * y + 1943 / 12500 * y ^ 3 - 10661 / 100000 * y ^ 5 + 743 / 25000 * y ^ 7 + 13 / 100000 * y ^ 9
theorem continuous_m₀ : Continuous m₀ := by unfold m₀; fun_prop

noncomputable def m₁ (y : ℝ) : ℝ := -1967 / 25000 + 5829 / 12500 * y ^ 2 - 10661 / 20000 * y ^ 4 + 5201 / 25000 * y ^ 6 + 117 / 100000 * y ^ 8
theorem continuous_m₁ : Continuous m₁ := by unfold m₁; fun_prop

noncomputable def m₂ (y : ℝ) : ℝ := 5829 / 6250 * y - 10661 / 5000 * y ^ 3 + 15603 / 12500 * y ^ 5 + 117 / 12500 * y ^ 7
theorem continuous_m₂ : Continuous m₂ := by unfold m₂; fun_prop

theorem hasDerivAt_h : ∀ y, HasDerivAt h (h₁ y) y :=
  hasDerivAt_of_pv [0, 81 / 500, 0, -319 / 1000, 0, 109 / 500, 0, -61 / 1000] (fun y => by simp only [h, pv]; ring) (fun y => by simp only [h₁, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem hasDerivAt_h₁ : ∀ y, HasDerivAt h₁ (h₂ y) y :=
  hasDerivAt_of_pv [81 / 500, 0, -957 / 1000, 0, 109 / 100, 0, -427 / 1000] (fun y => by simp only [h₁, pv]; ring) (fun y => by simp only [h₂, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem hasDerivAt_m₀ : ∀ y, HasDerivAt m₀ (m₁ y) y :=
  hasDerivAt_of_pv [0, -1967 / 25000, 0, 1943 / 12500, 0, -10661 / 100000, 0, 743 / 25000, 0, 13 / 100000, 0, 0] (fun y => by simp only [m₀, pv]; ring) (fun y => by simp only [m₁, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem hasDerivAt_m₁ : ∀ y, HasDerivAt m₁ (m₂ y) y :=
  hasDerivAt_of_pv [-1967 / 25000, 0, 5829 / 12500, 0, -10661 / 20000, 0, 5201 / 25000, 0, 117 / 100000, 0, 0] (fun y => by simp only [m₁, pv]; ring) (fun y => by simp only [m₂, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem mean : ∀ m : ℝ → ℝ, ContDiff ℝ 1 m → ZeroNearWalls m →
    -(10643 / 40000000) ≤ ∫ y in (-1 : ℝ)..1, (100 / 2151 * deriv m y ^ 2 + 100 / 2151 * h₁ y * deriv m y - 1361 / 50000 / 2 * (m y + h y) ^ 2) := by
  intro m hm hz
  have key := mean_ge (ν := 100 / 2151) (ℓ := 1361 / 50000) (c₀ := 2174721 / 23900000) (by norm_num) (by norm_num) (by norm_num) hasDerivAt_h hasDerivAt_h₁ continuous_h₂ hasDerivAt_m₀ hasDerivAt_m₁ continuous_m₂
    (by norm_num [m₀]) (by norm_num [m₀]) hm hz
  rw [integral_of_pv [-4097261 / 13443750000, 0, 157141961574907 / 44812500000000000, 0, -965841660866243 / 67218750000000000, 0, 2260707785803777 / 89625000000000000, 0, -135797239959879 / 5975000000000000, 0, 22592176459164521 / 2151000000000000000, 0, -108679932117019 / 53775000000000000, 0, -1709409997721 / 119500000000000000, 0, 2604018157 / 14937500000000000, 0, -230009 / 1000000000000000, 0, 0, 0, 0] (fun y => by simp only [h, h₁, m₀, m₁, pv]; ring),
    integral_of_pv [0, 0, 7120737477841 / 803264062500000000000000, 0, -229918129831 / 5041406250000000000000, 0, -356353798027141 / 14458753125000000000000000, 0, 104917845081169 / 321305625000000000000000, 0, -308379232075453 / 4284075000000000000000000, 0, -186882705676699 / 321305625000000000000000, 0, 183048468689159 / 714012500000000000000000, 0, 49821913323 / 373437500000000000000, 0, 313042249 / 25000000000000000000, 0, 0, 0, 0] (fun y => by simp only [h, h₂, m₀, m₂, pv]; ring)] at key
  refine le_trans ?_ key
  norm_num [pint]

theorem integral_h₁_sq : ∫ y in (-1 : ℝ)..1, h₁ y ^ 2 = 31278421 / 1407656250 := by
  rw [integral_of_pv [6561 / 250000, 0, -77517 / 250000, 0, 1269009 / 1000000, 0, -69519 / 31250, 0, 1002689 / 500000, 0, -46543 / 50000, 0, 182329 / 1000000] (fun y => by simp only [h₁, pv]; ring)]
  norm_num [pint]

end ShearStability.Cert.BoxD
