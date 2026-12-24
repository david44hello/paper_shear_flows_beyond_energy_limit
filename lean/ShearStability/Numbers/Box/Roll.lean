-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Numbers.Box.Poly

/-!
# The roll of Theorem 5

The profile of the roll with its derivatives, its coupling, and a polynomial bound of the coupling. The same for all four boxes.
-/

@[expose] public section

open Set

namespace ShearStability.Cert.Roll

open Row

/-- The profile `(1 - y²)² (1 - 0.247 y² + 0.029 y⁴)`. -/
noncomputable def R (y : ℝ) : ℝ := 1 - 2247 / 1000 * y ^ 2 + 1523 / 1000 * y ^ 4 - 61 / 200 * y ^ 6 + 29 / 1000 * y ^ 8
theorem continuous_R : Continuous R := by unfold R; fun_prop

noncomputable def R₁ (y : ℝ) : ℝ := -2247 / 500 * y + 1523 / 250 * y ^ 3 - 183 / 100 * y ^ 5 + 29 / 125 * y ^ 7
theorem continuous_R₁ : Continuous R₁ := by unfold R₁; fun_prop

noncomputable def R₂ (y : ℝ) : ℝ := -2247 / 500 + 4569 / 250 * y ^ 2 - 183 / 20 * y ^ 4 + 203 / 125 * y ^ 6
theorem continuous_R₂ : Continuous R₂ := by unfold R₂; fun_prop

noncomputable def R₃ (y : ℝ) : ℝ := 4569 / 125 * y - 183 / 5 * y ^ 3 + 1218 / 125 * y ^ 5
theorem continuous_R₃ : Continuous R₃ := by unfold R₃; fun_prop

noncomputable def R₄ (y : ℝ) : ℝ := 4569 / 125 - 549 / 5 * y ^ 2 + 1218 / 25 * y ^ 4
theorem continuous_R₄ : Continuous R₄ := by unfold R₄; fun_prop

/-- The second function of the coupling, `(β R + R'' / β) / 2` with `β = 5/3`. -/
noncomputable def B (y : ℝ) : ℝ := -7723 / 15000 + 36103 / 10000 * y ^ 2 - 1771 / 1200 * y ^ 4 + 6991 / 30000 * y ^ 6 + 29 / 1200 * y ^ 8
theorem continuous_B : Continuous B := by unfold B; fun_prop

/-- A bound of the coupling. -/
noncomputable def σ (y : ℝ) : ℝ := 66 / 125 + 19 / 8 * y ^ 2 - 2641 / 1000 * y ^ 4 + 679 / 1000 * y ^ 6
theorem continuous_σ : Continuous σ := by unfold σ; fun_prop

theorem hasDerivAt_R : ∀ y, HasDerivAt R (R₁ y) y :=
  hasDerivAt_of_pv [1, 0, -2247 / 1000, 0, 1523 / 1000, 0, -61 / 200, 0, 29 / 1000] (fun y => by simp only [R, pv]; ring) (fun y => by simp only [R₁, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem hasDerivAt_R₁ : ∀ y, HasDerivAt R₁ (R₂ y) y :=
  hasDerivAt_of_pv [0, -2247 / 500, 0, 1523 / 250, 0, -183 / 100, 0, 29 / 125] (fun y => by simp only [R₁, pv]; ring) (fun y => by simp only [R₂, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem hasDerivAt_R₂ : ∀ y, HasDerivAt R₂ (R₃ y) y :=
  hasDerivAt_of_pv [-2247 / 500, 0, 4569 / 250, 0, -183 / 20, 0, 203 / 125] (fun y => by simp only [R₂, pv]; ring) (fun y => by simp only [R₃, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem hasDerivAt_R₃ : ∀ y, HasDerivAt R₃ (R₄ y) y :=
  hasDerivAt_of_pv [0, 4569 / 125, 0, -183 / 5, 0, 1218 / 125] (fun y => by simp only [R₃, pv]; ring) (fun y => by simp only [R₄, pv, pd, pdFrom, List.tail]; push_cast; ring)

theorem profile : RollProfile R R₁ R₂ R₃ R₄ := ⟨hasDerivAt_R, hasDerivAt_R₁, hasDerivAt_R₂, hasDerivAt_R₃, continuous_R₄⟩

theorem B_eq (y : ℝ) : (5 / 3 * R y + R₂ y / (5 / 3)) / 2 = B y := by simp only [R, R₂, B]; ring

theorem testMinus : test 2 64 8 [18, 11, 9, 6, 3, 4, 6, 5, 2] [false, true]
    [[(cons 47126 0 (cons 0 0 (cons 34191 0 (cons 0 0 (cons 0 114185 (cons 0 0 (cons 33749 0 (cons 0 0 (cons 0 725 nil))))))))), (cons 0 0 (cons 0 269640 (cons 0 0 (cons 365520 0 (cons 0 0 (cons 0 109800 (cons 0 0 (cons 13920 0 nil))))))))], [(cons 47126 0 (cons 0 0 (cons 34191 0 (cons 0 0 (cons 0 114185 (cons 0 0 (cons 33749 0 (cons 0 0 (cons 0 725 nil)))))))))]] = true := by decide +kernel

theorem boundMinus {y t : ℝ} (hy0 : y ≠ 0) (hy : |y| ≤ 1) (ht : t ^ 2 = 1) : 0 ≤ 2 * σ y - B y + t * R₁ y := by
  have h := quadV_nonneg_of_test (by norm_num) testMinus hy0 hy (fun i => if i = 0 then 1 else t)
  have e : quadV (fun r => ev r y) [[(cons 47126 0 (cons 0 0 (cons 34191 0 (cons 0 0 (cons 0 114185 (cons 0 0 (cons 33749 0 (cons 0 0 (cons 0 725 nil))))))))), (cons 0 0 (cons 0 269640 (cons 0 0 (cons 365520 0 (cons 0 0 (cons 0 109800 (cons 0 0 (cons 13920 0 nil))))))))], [(cons 47126 0 (cons 0 0 (cons 34191 0 (cons 0 0 (cons 0 114185 (cons 0 0 (cons 33749 0 (cons 0 0 (cons 0 725 nil)))))))))]] (fun i => if i = 0 then 1 else t) = 60000 * (2 * σ y - B y + t * R₁ y) := by
    simp only [quadV, linV, tl, ev_cons, ev_nil, σ, B, R₁]
    norm_num
    linear_combination (47126 + 34191 * y ^ 2 - 114185 * y ^ 4 + 33749 * y ^ 6 - 725 * y ^ 8) * ht
  rw [e] at h
  linarith

theorem testPlus : test 2 64 8 [9, 4, 2, 4, 8, 16, 21] [false, true]
    [[(cons 16234 0 (cons 0 0 (cons 250809 0 (cons 0 0 (cons 0 202735 (cons 0 0 (cons 47731 0 (cons 0 0 (cons 725 0 nil))))))))), (cons 0 0 (cons 0 269640 (cons 0 0 (cons 365520 0 (cons 0 0 (cons 0 109800 (cons 0 0 (cons 13920 0 nil))))))))], [(cons 16234 0 (cons 0 0 (cons 250809 0 (cons 0 0 (cons 0 202735 (cons 0 0 (cons 47731 0 (cons 0 0 (cons 725 0 nil)))))))))]] = true := by decide +kernel

theorem boundPlus {y t : ℝ} (hy0 : y ≠ 0) (hy : |y| ≤ 1) (ht : t ^ 2 = 1) : 0 ≤ 2 * σ y + B y + t * R₁ y := by
  have h := quadV_nonneg_of_test (by norm_num) testPlus hy0 hy (fun i => if i = 0 then 1 else t)
  have e : quadV (fun r => ev r y) [[(cons 16234 0 (cons 0 0 (cons 250809 0 (cons 0 0 (cons 0 202735 (cons 0 0 (cons 47731 0 (cons 0 0 (cons 725 0 nil))))))))), (cons 0 0 (cons 0 269640 (cons 0 0 (cons 365520 0 (cons 0 0 (cons 0 109800 (cons 0 0 (cons 13920 0 nil))))))))], [(cons 16234 0 (cons 0 0 (cons 250809 0 (cons 0 0 (cons 0 202735 (cons 0 0 (cons 47731 0 (cons 0 0 (cons 725 0 nil)))))))))]] (fun i => if i = 0 then 1 else t) = 60000 * (2 * σ y + B y + t * R₁ y) := by
    simp only [quadV, linV, tl, ev_cons, ev_nil, σ, B, R₁]
    norm_num
    linear_combination (16234 + 250809 * y ^ 2 - 202735 * y ^ 4 + 47731 * y ^ 6 + 725 * y ^ 8) * ht
  rw [e] at h
  linarith

theorem bound : ∀ y ∈ Icc (-1 : ℝ) 1, (|R₁ y| + |B y|) / 2 ≤ σ y := by
  intro y hy
  rcases eq_or_ne y 0 with h0 | h0
  · rw [h0]; norm_num [R₁, B, σ, abs_of_nonneg, abs_of_nonpos]
  · have h1 : |y| ≤ 1 := abs_le.2 hy
    have a1 := boundMinus h0 h1 (t := 1) (by norm_num)
    have a2 := boundMinus h0 h1 (t := -1) (by norm_num)
    have a3 := boundPlus h0 h1 (t := 1) (by norm_num)
    have a4 := boundPlus h0 h1 (t := -1) (by norm_num)
    rcases abs_cases (R₁ y) with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases abs_cases (B y) with ⟨e2, -⟩ | ⟨e2, -⟩ <;> rw [e1, e2] <;> linarith

theorem σ_le : ∀ y ∈ Icc (-1 : ℝ) 1, σ y ≤ 23 / 20 := by
  intro y hy
  have h0 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  simp only [σ]
  nlinarith [mul_nonneg h0 (sq_nonneg (y ^ 2 - 579 / 1000)), sq_nonneg (y ^ 2 - 579 / 1000), sq_nonneg y]

theorem σ_nonneg : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ σ y := fun y hy => le_trans (by positivity) (bound y hy)

/-- The remainder of the gradient term for `Λ = 9559 / 1000`, squared and integrated. -/
theorem integral_rest : ∫ y in (-1 : ℝ)..1, rollRest (5 / 3) (9559 / 1000) R R₂ R₄ y ^ 2 = 10940625323954533 / 832049560546875000 := by
  rw [integral_of_pv [125135835806569 / 12656250000000000, 0, -1719498701126059 / 4218750000000000, 0, 272814047540311141 / 50625000000000000, 0, -642236253460993121 / 25312500000000000, 0, 2724789081208821443 / 50625000000000000, 0, -6771114561877361 / 126562500000000, 0, 122559373096890899 / 5625000000000000, 0, -1755722942632429 / 1012500000000000, 0, 3132542470201 / 81000000000000] (fun y => by simp only [rollRest, R, R₂, R₄, pv]; ring)]
  norm_num [pint]

theorem integral_norm : ∫ y in (-1 : ℝ)..1, (R y ^ 2 + (R₁ y / (5 / 3)) ^ 2) = 38168490944 / 23009765625 := by
  rw [integral_of_pv [1, 0, 17353581 / 6250000, 0, -290418839 / 25000000, 0, 147842743 / 12500000, 0, -125732449 / 25000000, 0, 3637049 / 3125000, 0, -621621 / 5000000, 0, 21083 / 12500000, 0, 841 / 1000000] (fun y => by simp only [R, R₁, pv]; ring)]
  norm_num [pint]

end ShearStability.Cert.Roll
