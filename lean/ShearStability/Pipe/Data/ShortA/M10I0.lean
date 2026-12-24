-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 10, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m10i0 : Form :=
  .cons 0 0 (cons 0 1822190 (cons 0 0 (cons 3063187 0 (cons 0 0 (cons 175321 0 (cons 0 0 (cons 0 1164764 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 22558430 0 (cons 0 0 (cons 0 76773462 (cons 0 0 (cons 93356458 0 (cons 0 0 (cons 0 35986574 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 15833966 0 (cons 0 0 (cons 0 46139868 (cons 0 0 (cons 35695731 0 (cons 0 0 (cons 0 5362703 nil)))))))) <|
  .cons 0 4 (cons 0 9937333 (cons 0 0 (cons 29672722 0 (cons 0 0 (cons 0 33951722 (cons 0 0 (cons 12668558 0 nil))))))) <|
  .cons 0 5 (cons 0 1709 (cons 0 0 (cons 37761 0 (cons 0 0 (cons 0 148318 (cons 0 0 (cons 113619 0 nil))))))) <|
  .cons 1 1 (cons 0 1822190 (cons 0 0 (cons 3063187 0 (cons 0 0 (cons 175321 0 (cons 0 0 (cons 0 1164764 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 15833966 (cons 0 0 (cons 46139868 0 (cons 0 0 (cons 0 35695731 (cons 0 0 (cons 5362703 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 22558430 0 (cons 0 0 (cons 0 76773462 (cons 0 0 (cons 93356458 0 (cons 0 0 (cons 0 35986574 nil)))))))) <|
  .cons 1 4 (cons 1709 0 (cons 0 0 (cons 0 37761 (cons 0 0 (cons 148318 0 (cons 0 0 (cons 0 113619 nil))))))) <|
  .cons 1 5 (cons 0 9937333 (cons 0 0 (cons 29672722 0 (cons 0 0 (cons 0 33951722 (cons 0 0 (cons 12668558 0 nil))))))) <|
  .cons 2 2 (cons 0 36067651 (cons 0 0 (cons 48323176 0 (cons 0 0 (cons 0 350627209 (cons 0 0 (cons 447865275 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 14736002 0 (cons 0 0 (cons 0 69549148 (cons 0 0 (cons 98150646 0 (cons 0 0 (cons 0 52839538 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 8516598 (cons 0 0 (cons 109573756 0 (cons 0 0 (cons 0 193639477 (cons 0 0 (cons 92687238 0 nil)))))))) <|
  .cons 3 3 (cons 0 36067651 (cons 0 0 (cons 48323176 0 (cons 0 0 (cons 0 350627209 (cons 0 0 (cons 447865275 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 8516598 0 (cons 0 0 (cons 0 109573756 (cons 0 0 (cons 193639477 0 (cons 0 0 (cons 0 92687238 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 14736002 0 (cons 0 0 (cons 0 69549148 (cons 0 0 (cons 98150646 0 (cons 0 0 (cons 0 52839538 nil)))))))) <|
  .cons 4 4 (cons 0 2791781 (cons 0 0 (cons 2354484 0 (cons 0 0 (cons 129616 0 (cons 0 0 (cons 4351778 0 nil))))))) <|
  .cons 5 5 (cons 0 2791781 (cons 0 0 (cons 2354484 0 (cons 0 0 (cons 129616 0 (cons 0 0 (cons 4351778 0 nil))))))) <|
  .nil

noncomputable def m10i0_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m10i0_x : Row := (cons 70789824 0 nil)
noncomputable def m10i0_p : Row := (cons 1106091 0 nil)

theorem m10i0_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m10i0_t m10i0_x m10i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m10i0_1 : checkHigh 20480 8 10 0 (cst 0 256) 256 14 [81, 50, 31, 34, 18, 11, 12, 10, 6, 3] m10i0_t m10i0_x m10i0_p m10i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m10i0_2 : checkHigh 20480 8 10 32 (cst 768 0) 256 14 [81, 50, 31, 25, 20, 12, 9, 9, 9, 5, 5] m10i0_t m10i0_x m10i0_p m10i0 = true := by decide +kernel

theorem m10i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((10 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m10i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m10i0_1 m10i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
