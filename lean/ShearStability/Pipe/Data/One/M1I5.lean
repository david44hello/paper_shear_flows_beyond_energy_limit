-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 1, interval 5
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.One

open ShearStability.Tube Row

noncomputable def m1i5 : Form :=
  .cons 0 0 (cons 0 16754 (cons 0 0 (cons 207421 0 (cons 0 0 (cons 0 297479 (cons 0 0 (cons 117954 0 nil))))))) <|
  .cons 0 2 (cons 117726 0 (cons 0 0 (cons 941321 0 (cons 0 0 (cons 0 707185 (cons 0 0 (cons 0 55642 nil))))))) <|
  .cons 0 3 (cons 439920 0 (cons 0 0 (cons 0 2029635 (cons 0 0 (cons 2527888 0 (cons 0 0 (cons 0 937094 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 155997 (cons 0 0 (cons 522645 0 (cons 0 0 (cons 0 679187 (cons 0 0 (cons 306460 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 29006 0 (cons 0 0 (cons 0 182629 (cons 0 0 (cons 285173 0 (cons 0 0 (cons 0 131669 nil)))))))) <|
  .cons 1 1 (cons 0 16754 (cons 0 0 (cons 207421 0 (cons 0 0 (cons 0 297479 (cons 0 0 (cons 117954 0 nil))))))) <|
  .cons 1 2 (cons 0 439920 (cons 0 0 (cons 2029635 0 (cons 0 0 (cons 0 2527888 (cons 0 0 (cons 937094 0 nil))))))) <|
  .cons 1 3 (cons 117726 0 (cons 0 0 (cons 941321 0 (cons 0 0 (cons 0 707185 (cons 0 0 (cons 0 55642 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 29006 (cons 0 0 (cons 182629 0 (cons 0 0 (cons 0 285173 (cons 0 0 (cons 131669 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 155997 (cons 0 0 (cons 522645 0 (cons 0 0 (cons 0 679187 (cons 0 0 (cons 306460 0 nil)))))))) <|
  .cons 2 2 (cons 0 158370 (cons 0 0 (cons 0 2044007 (cons 0 0 (cons 13104883 0 (cons 0 0 (cons 0 7199009 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 695007 0 (cons 0 0 (cons 0 1908161 (cons 0 0 (cons 1050746 0 (cons 0 0 (cons 74939 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 30273 (cons 0 0 (cons 536108 0 (cons 0 0 (cons 0 893656 (cons 0 0 (cons 390454 0 nil)))))))) <|
  .cons 3 3 (cons 0 158370 (cons 0 0 (cons 0 2044007 (cons 0 0 (cons 13104883 0 (cons 0 0 (cons 0 7199009 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 30273 0 (cons 0 0 (cons 0 536108 (cons 0 0 (cons 893656 0 (cons 0 0 (cons 0 390454 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 695007 0 (cons 0 0 (cons 0 1908161 (cons 0 0 (cons 1050746 0 (cons 0 0 (cons 74939 0 nil)))))))) <|
  .cons 4 4 (cons 0 23529 (cons 0 0 (cons 119359 0 (cons 0 0 (cons 0 184637 (cons 0 0 (cons 115677 0 nil))))))) <|
  .cons 5 5 (cons 0 23529 (cons 0 0 (cons 119359 0 (cons 0 0 (cons 0 184637 (cons 0 0 (cons 115677 0 nil))))))) <|
  .nil

noncomputable def m1i5_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m1i5_x : Row := (cons 2752256 0 nil)
noncomputable def m1i5_p : Row := (cons 43004 0 nil)

theorem m1i5_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 53248 0) (cst 53248 0) m1i5_t m1i5_x m1i5_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i5_1 : checkOne 320 8 36 (cst 1232 0) 256 14 [45, 27, 30, 24, 20, 16, 18, 15, 16, 13, 14, 9, 9] m1i5_t m1i5_x m1i5_p m1i5 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i5_2 : checkOne 320 8 52 (cst 2640 0) 256 14 [45, 37, 41, 33, 20, 16, 18, 11, 12, 9, 7, 7] m1i5_t m1i5_x m1i5_p m1i5 = true := by decide +kernel

theorem m1i5_pos {a : ℝ} (h1 : (9 / 2 : ℝ) ≤ a) (h2 : a ≤ (13 / 2 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 36) (H := 8) (pipeNums_of_ok m1i5_n (by norm_num) (by norm_num) (by norm_num)) m1i5_1 m1i5_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.One
