-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 8, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m8i1 : Form :=
  .cons 0 0 (cons 0 1455418 (cons 0 0 (cons 982505 0 (cons 0 0 (cons 4084444 0 (cons 0 0 (cons 0 3493750 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 87153468 0 (cons 0 0 (cons 0 340895950 (cons 0 0 (cons 480358650 0 (cons 0 0 (cons 0 222008864 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 18851641 0 (cons 0 0 (cons 0 62094708 (cons 0 0 (cons 59264986 0 (cons 0 0 (cons 0 16004646 nil)))))))) <|
  .cons 0 4 (cons 0 8034209 (cons 0 0 (cons 25673824 0 (cons 0 0 (cons 0 33538563 (cons 0 0 (cons 15316825 0 nil))))))) <|
  .cons 0 5 (cons 52792 0 (cons 0 0 (cons 0 311588 (cons 0 0 (cons 239767 0 (cons 0 0 (cons 21718 0 nil))))))) <|
  .cons 1 1 (cons 0 1455418 (cons 0 0 (cons 982505 0 (cons 0 0 (cons 4084444 0 (cons 0 0 (cons 0 3493750 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 18851641 (cons 0 0 (cons 62094708 0 (cons 0 0 (cons 0 59264986 (cons 0 0 (cons 16004646 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 87153468 0 (cons 0 0 (cons 0 340895950 (cons 0 0 (cons 480358650 0 (cons 0 0 (cons 0 222008864 nil)))))))) <|
  .cons 1 4 (cons 0 52792 (cons 0 0 (cons 311588 0 (cons 0 0 (cons 0 239767 (cons 0 0 (cons 0 21718 nil))))))) <|
  .cons 1 5 (cons 0 8034209 (cons 0 0 (cons 25673824 0 (cons 0 0 (cons 0 33538563 (cons 0 0 (cons 15316825 0 nil))))))) <|
  .cons 2 2 (cons 0 25701403 (cons 0 0 (cons 0 158842356 (cons 0 0 (cons 313509862 0 (cons 0 0 (cons 17980743 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 24942349 0 (cons 0 0 (cons 0 46764921 (cons 0 0 (cons 0 44091984 (cons 0 0 (cons 54446153 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 4977347 (cons 0 0 (cons 89725591 0 (cons 0 0 (cons 0 162507055 (cons 0 0 (cons 77876607 0 nil)))))))) <|
  .cons 3 3 (cons 0 25701403 (cons 0 0 (cons 0 158842356 (cons 0 0 (cons 313509862 0 (cons 0 0 (cons 17980743 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 4977347 0 (cons 0 0 (cons 0 89725591 (cons 0 0 (cons 162507055 0 (cons 0 0 (cons 0 77876607 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 24942349 0 (cons 0 0 (cons 0 46764921 (cons 0 0 (cons 0 44091984 (cons 0 0 (cons 54446153 0 nil)))))))) <|
  .cons 4 4 (cons 0 2573185 (cons 0 0 (cons 1787381 0 (cons 0 0 (cons 2821050 0 (cons 0 0 (cons 352863 0 nil))))))) <|
  .cons 5 5 (cons 0 2573185 (cons 0 0 (cons 1787381 0 (cons 0 0 (cons 2821050 0 (cons 0 0 (cons 352863 0 nil))))))) <|
  .nil

noncomputable def m8i1_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m8i1_x : Row := (cons 70789824 0 nil)
noncomputable def m8i1_p : Row := (cons 1106091 0 nil)

theorem m8i1_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m8i1_t m8i1_x m8i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m8i1_1 : checkHigh 20480 8 8 32 (cst 448 0) 256 14 [81, 50, 31, 25, 15, 12, 9, 9, 9, 8, 5, 2] m8i1_t m8i1_x m8i1_p m8i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m8i1_2 : checkHigh 20480 8 8 80 (cst 5824 0) 256 14 [60, 67, 30, 24, 20, 12, 9, 9, 9, 6, 5, 5] m8i1_t m8i1_x m8i1_p m8i1 = true := by decide +kernel

theorem m8i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((8 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m8i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m8i1_1 m8i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
