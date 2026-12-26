-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 2, interval 2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m2i2 : Form :=
  .cons 0 0 (cons 0 3489974 (cons 0 0 (cons 22651389 0 (cons 0 0 (cons 0 35335412 (cons 0 0 (cons 17085354 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 39436610 0 (cons 0 0 (cons 0 44070164 (cons 0 0 (cons 0 25681355 (cons 0 0 (cons 42352543 0 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 153561935 0 (cons 0 0 (cons 0 655948493 (cons 0 0 (cons 789437159 0 (cons 0 0 (cons 0 285627986 nil)))))))) <|
  .cons 0 4 (cons 0 4904741 (cons 0 0 (cons 6906863 0 (cons 0 0 (cons 8923930 0 (cons 0 0 (cons 0 11861570 nil))))))) <|
  .cons 0 5 (cons 86564 0 (cons 0 0 (cons 0 99932 (cons 0 0 (cons 0 5180767 (cons 0 0 (cons 5182393 0 nil))))))) <|
  .cons 1 1 (cons 0 3489974 (cons 0 0 (cons 22651389 0 (cons 0 0 (cons 0 35335412 (cons 0 0 (cons 17085354 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 153561935 (cons 0 0 (cons 655948493 0 (cons 0 0 (cons 0 789437159 (cons 0 0 (cons 285627986 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 39436610 0 (cons 0 0 (cons 0 44070164 (cons 0 0 (cons 0 25681355 (cons 0 0 (cons 42352543 0 nil)))))))) <|
  .cons 1 4 (cons 0 86564 (cons 0 0 (cons 99932 0 (cons 0 0 (cons 5180767 0 (cons 0 0 (cons 0 5182393 nil))))))) <|
  .cons 1 5 (cons 0 4904741 (cons 0 0 (cons 6906863 0 (cons 0 0 (cons 8923930 0 (cons 0 0 (cons 0 11861570 nil))))))) <|
  .cons 2 2 (cons 142596287 0 (cons 0 0 (cons 0 643758403 (cons 0 0 (cons 1182504846 0 (cons 0 0 (cons 0 496245316 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 16013613 0 (cons 0 0 (cons 0 93300162 (cons 0 0 (cons 176508784 0 (cons 0 0 (cons 0 106560379 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 23939189 0 (cons 0 0 (cons 0 136924709 (cons 0 0 (cons 158115661 0 (cons 0 0 (cons 0 43480759 nil)))))))) <|
  .cons 3 3 (cons 142596287 0 (cons 0 0 (cons 0 643758403 (cons 0 0 (cons 1182504846 0 (cons 0 0 (cons 0 496245316 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 23939189 (cons 0 0 (cons 136924709 0 (cons 0 0 (cons 0 158115661 (cons 0 0 (cons 43480759 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 16013613 0 (cons 0 0 (cons 0 93300162 (cons 0 0 (cons 176508784 0 (cons 0 0 (cons 0 106560379 nil)))))))) <|
  .cons 4 4 (cons 0 3868981 (cons 0 0 (cons 12778887 0 (cons 0 0 (cons 0 16179820 (cons 0 0 (cons 9842304 0 nil))))))) <|
  .cons 5 5 (cons 0 3868981 (cons 0 0 (cons 12778887 0 (cons 0 0 (cons 0 16179820 (cons 0 0 (cons 9842304 0 nil))))))) <|
  .nil

noncomputable def m2i2_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m2i2_x : Row := (cons 70789824 0 nil)
noncomputable def m2i2_p : Row := (cons 1106091 0 nil)

theorem m2i2_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m2i2_t m2i2_x m2i2_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i2_1 : checkHigh 20480 8 2 16 (cst 192 0) 256 14 [9, 9, 9, 9, 9, 9, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 13, 10, 11, 9, 9, 9, 13, 10, 11, 7, 3] m2i2_t m2i2_x m2i2_p m2i2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i2_2 : checkHigh 20480 8 2 32 (cst 960 0) 256 14 [9, 9, 9, 13, 14, 21, 23, 18, 20, 22, 18, 15, 12, 9, 9, 9, 6, 6, 6, 6, 2] m2i2_t m2i2_x m2i2_p m2i2 = true := by decide +kernel

theorem m2i2_pos {a : ℝ} (h1 : (2 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 16) (H := 8) (pipeNums_of_ok m2i2_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i2_1 m2i2_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
