-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 1, interval 2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.One

open ShearStability.Tube Row

noncomputable def m1i2 : Form :=
  .cons 0 0 (cons 28719 0 (cons 0 0 (cons 235369 0 (cons 0 0 (cons 0 262317 (cons 0 0 (cons 28601 0 nil))))))) <|
  .cons 0 2 (cons 139028 0 (cons 0 0 (cons 1382497 0 (cons 0 0 (cons 0 1002286 (cons 0 0 (cons 0 170552 nil))))))) <|
  .cons 0 3 (cons 789827 0 (cons 0 0 (cons 0 6501498 (cons 0 0 (cons 11085744 0 (cons 0 0 (cons 0 5390775 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 52465 (cons 0 0 (cons 0 39137 (cons 0 0 (cons 170194 0 (cons 0 0 (cons 0 98572 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 85710 0 (cons 0 0 (cons 0 740708 (cons 0 0 (cons 1380883 0 (cons 0 0 (cons 0 725296 nil)))))))) <|
  .cons 1 1 (cons 28719 0 (cons 0 0 (cons 235369 0 (cons 0 0 (cons 0 262317 (cons 0 0 (cons 28601 0 nil))))))) <|
  .cons 1 2 (cons 0 789827 (cons 0 0 (cons 6501498 0 (cons 0 0 (cons 0 11085744 (cons 0 0 (cons 5390775 0 nil))))))) <|
  .cons 1 3 (cons 139028 0 (cons 0 0 (cons 1382497 0 (cons 0 0 (cons 0 1002286 (cons 0 0 (cons 0 170552 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 85710 (cons 0 0 (cons 740708 0 (cons 0 0 (cons 0 1380883 (cons 0 0 (cons 725296 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 52465 (cons 0 0 (cons 0 39137 (cons 0 0 (cons 170194 0 (cons 0 0 (cons 0 98572 nil)))))))) <|
  .cons 2 2 (cons 0 93983 (cons 0 0 (cons 1008468 0 (cons 0 0 (cons 3537652 0 (cons 0 0 (cons 0 1080721 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 354913 0 (cons 0 0 (cons 0 1480198 (cons 0 0 (cons 1290515 0 (cons 0 0 (cons 0 321035 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 342130 (cons 0 0 (cons 0 106909 (cons 0 0 (cons 3076285 0 (cons 0 0 (cons 0 2592351 nil)))))))) <|
  .cons 3 3 (cons 0 93983 (cons 0 0 (cons 1008468 0 (cons 0 0 (cons 3537652 0 (cons 0 0 (cons 0 1080721 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 342130 0 (cons 0 0 (cons 106909 0 (cons 0 0 (cons 0 3076285 (cons 0 0 (cons 2592351 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 354913 0 (cons 0 0 (cons 0 1480198 (cons 0 0 (cons 1290515 0 (cons 0 0 (cons 0 321035 nil)))))))) <|
  .cons 4 4 (cons 0 14639 (cons 0 0 (cons 74439 0 (cons 0 0 (cons 0 150445 (cons 0 0 (cons 126167 0 nil))))))) <|
  .cons 5 5 (cons 0 14639 (cons 0 0 (cons 74439 0 (cons 0 0 (cons 0 150445 (cons 0 0 (cons 126167 0 nil))))))) <|
  .nil

noncomputable def m1i2_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m1i2_x : Row := (cons 2752256 0 nil)
noncomputable def m1i2_p : Row := (cons 43004 0 nil)

theorem m1i2_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 53248 0) (cst 53248 0) m1i2_t m1i2_x m1i2_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i2_1 : checkOne 320 8 22 (cst 483 0) 256 14 [24, 20, 16, 18, 15, 16, 18, 15, 12, 13, 10, 11, 9, 9, 13, 10, 8, 6, 6, 5, 2] m1i2_t m1i2_x m1i2_p m1i2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i2_2 : checkOne 320 8 24 (cst 575 0) 256 14 [45, 27, 30, 24, 20, 16, 13, 10, 11, 9, 9, 9, 9, 6, 6, 6, 4, 2] m1i2_t m1i2_x m1i2_p m1i2 = true := by decide +kernel

theorem m1i2_pos {a : ℝ} (h1 : (11 / 4 : ℝ) ≤ a) (h2 : a ≤ (3 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 22) (H := 1) (pipeNums_of_ok m1i2_n (by norm_num) (by norm_num) (by norm_num)) m1i2_1 m1i2_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.One
