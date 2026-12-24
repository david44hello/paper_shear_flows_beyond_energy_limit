-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 10, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m10i0 : Form :=
  .cons 0 0 (cons 0 28243 (cons 0 0 (cons 47300 0 (cons 0 0 (cons 3097 0 (cons 0 0 (cons 0 18227 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 349951 0 (cons 0 0 (cons 0 1189022 (cons 0 0 (cons 1443831 0 (cons 0 0 (cons 0 555486 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 234449 0 (cons 0 0 (cons 0 700631 (cons 0 0 (cons 566777 0 (cons 0 0 (cons 0 100211 nil)))))))) <|
  .cons 0 4 (cons 0 154995 (cons 0 0 (cons 462813 0 (cons 0 0 (cons 0 529474 (cons 0 0 (cons 197489 0 nil))))))) <|
  .cons 0 5 (cons 0 10 (cons 0 0 (cons 350 0 (cons 0 0 (cons 0 1776 (cons 0 0 (cons 1456 0 nil))))))) <|
  .cons 1 1 (cons 0 28243 (cons 0 0 (cons 47300 0 (cons 0 0 (cons 3097 0 (cons 0 0 (cons 0 18227 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 234449 (cons 0 0 (cons 700631 0 (cons 0 0 (cons 0 566777 (cons 0 0 (cons 100211 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 349951 0 (cons 0 0 (cons 0 1189022 (cons 0 0 (cons 1443831 0 (cons 0 0 (cons 0 555486 nil)))))))) <|
  .cons 1 4 (cons 10 0 (cons 0 0 (cons 0 350 (cons 0 0 (cons 1776 0 (cons 0 0 (cons 0 1456 nil))))))) <|
  .cons 1 5 (cons 0 154995 (cons 0 0 (cons 462813 0 (cons 0 0 (cons 0 529474 (cons 0 0 (cons 197489 0 nil))))))) <|
  .cons 2 2 (cons 0 563513 (cons 0 0 (cons 735765 0 (cons 0 0 (cons 0 5417035 (cons 0 0 (cons 6954666 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 230083 0 (cons 0 0 (cons 0 1088065 (cons 0 0 (cons 1538617 0 (cons 0 0 (cons 0 829001 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 100313 (cons 0 0 (cons 1525040 0 (cons 0 0 (cons 0 2742959 (cons 0 0 (cons 1319721 0 nil)))))))) <|
  .cons 3 3 (cons 0 563513 (cons 0 0 (cons 735765 0 (cons 0 0 (cons 0 5417035 (cons 0 0 (cons 6954666 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 100313 0 (cons 0 0 (cons 0 1525040 (cons 0 0 (cons 2742959 0 (cons 0 0 (cons 0 1319721 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 230083 0 (cons 0 0 (cons 0 1088065 (cons 0 0 (cons 1538617 0 (cons 0 0 (cons 0 829001 nil)))))))) <|
  .cons 4 4 (cons 0 43465 (cons 0 0 (cons 35548 0 (cons 0 0 (cons 4274 0 (cons 0 0 (cons 66785 0 nil))))))) <|
  .cons 5 5 (cons 0 43465 (cons 0 0 (cons 35548 0 (cons 0 0 (cons 4274 0 (cons 0 0 (cons 66785 0 nil))))))) <|
  .nil

noncomputable def m10i0_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m10i0_x : Row := (cons 3387392 0 nil)
noncomputable def m10i0_p : Row := (cons 52928 0 nil)

theorem m10i0_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m10i0_t m10i0_x m10i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m10i0_1 : checkHigh 320 8 10 0 (cst 0 256) 256 14 [81, 50, 31, 25, 20, 12, 13, 9, 8, 5, 2] m10i0_t m10i0_x m10i0_p m10i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m10i0_2 : checkHigh 320 8 10 32 (cst 768 0) 256 14 [81, 50, 31, 25, 20, 12, 9, 9, 9, 5, 5] m10i0_t m10i0_x m10i0_p m10i0 = true := by decide +kernel

theorem m10i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((10 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m10i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m10i0_1 m10i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
