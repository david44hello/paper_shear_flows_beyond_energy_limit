-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 2, interval 2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m2i2 : Form :=
  .cons 0 0 (cons 0 58004 (cons 0 0 (cons 400320 0 (cons 0 0 (cons 0 579399 (cons 0 0 (cons 317175 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 207544 0 (cons 0 0 (cons 424994 0 (cons 0 0 (cons 0 784758 (cons 0 0 (cons 579779 0 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 2075086 0 (cons 0 0 (cons 0 8802580 (cons 0 0 (cons 9562339 0 (cons 0 0 (cons 0 2805681 nil)))))))) <|
  .cons 0 4 (cons 0 77306 (cons 0 0 (cons 89725 0 (cons 0 0 (cons 11753 0 (cons 0 0 (cons 0 104417 nil))))))) <|
  .cons 0 5 (cons 10 0 (cons 0 0 (cons 0 32501 (cons 0 0 (cons 38337 0 (cons 0 0 (cons 0 7967 nil))))))) <|
  .cons 1 1 (cons 0 58004 (cons 0 0 (cons 400320 0 (cons 0 0 (cons 0 579399 (cons 0 0 (cons 317175 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 2075086 (cons 0 0 (cons 8802580 0 (cons 0 0 (cons 0 9562339 (cons 0 0 (cons 2805681 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 207544 0 (cons 0 0 (cons 424994 0 (cons 0 0 (cons 0 784758 (cons 0 0 (cons 579779 0 nil)))))))) <|
  .cons 1 4 (cons 0 10 (cons 0 0 (cons 32501 0 (cons 0 0 (cons 0 38337 (cons 0 0 (cons 7967 0 nil))))))) <|
  .cons 1 5 (cons 0 77306 (cons 0 0 (cons 89725 0 (cons 0 0 (cons 11753 0 (cons 0 0 (cons 0 104417 nil))))))) <|
  .cons 2 2 (cons 973169 0 (cons 0 0 (cons 0 4485233 (cons 0 0 (cons 10472099 0 (cons 0 0 (cons 0 4104799 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 55444 (cons 0 0 (cons 0 379871 (cons 0 0 (cons 312269 0 (cons 0 0 (cons 0 117602 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 380839 0 (cons 0 0 (cons 0 1719553 (cons 0 0 (cons 1904733 0 (cons 0 0 (cons 0 519265 nil)))))))) <|
  .cons 3 3 (cons 973169 0 (cons 0 0 (cons 0 4485233 (cons 0 0 (cons 10472099 0 (cons 0 0 (cons 0 4104799 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 380839 (cons 0 0 (cons 1719553 0 (cons 0 0 (cons 0 1904733 (cons 0 0 (cons 519265 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 55444 (cons 0 0 (cons 0 379871 (cons 0 0 (cons 312269 0 (cons 0 0 (cons 0 117602 nil)))))))) <|
  .cons 4 4 (cons 0 59548 (cons 0 0 (cons 210060 0 (cons 0 0 (cons 0 166119 (cons 0 0 (cons 73858 0 nil))))))) <|
  .cons 5 5 (cons 0 59548 (cons 0 0 (cons 210060 0 (cons 0 0 (cons 0 166119 (cons 0 0 (cons 73858 0 nil))))))) <|
  .nil

noncomputable def m2i2_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m2i2_x : Row := (cons 3387392 0 nil)
noncomputable def m2i2_p : Row := (cons 52928 0 nil)

theorem m2i2_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m2i2_t m2i2_x m2i2_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i2_1 : checkHigh 320 8 2 8 (cst 60 0) 256 14 [6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 6, 6, 5, 2] m2i2_t m2i2_x m2i2_p m2i2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i2_2 : checkHigh 320 8 2 12 (cst 140 0) 256 14 [6, 6, 6, 6, 9, 9, 9, 13, 14, 11, 12, 13, 14, 15, 16, 13, 10, 8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 2] m2i2_t m2i2_x m2i2_p m2i2 = true := by decide +kernel

theorem m2i2_pos {a : ℝ} (h1 : (1 : ℝ) ≤ a) (h2 : a ≤ (3 / 2 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 8) (H := 2) (pipeNums_of_ok m2i2_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i2_1 m2i2_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
