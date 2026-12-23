-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 2, interval 5
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m2i5 : Form :=
  .cons 0 0 (cons 0 32784 (cons 0 0 (cons 121375 0 (cons 0 0 (cons 0 104922 (cons 0 0 (cons 19575 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 923080 0 (cons 0 0 (cons 0 2971892 (cons 0 0 (cons 4581021 0 (cons 0 0 (cons 0 2417967 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 975562 0 (cons 0 0 (cons 0 4468751 (cons 0 0 (cons 5830692 0 (cons 0 0 (cons 0 2336848 nil)))))))) <|
  .cons 0 4 (cons 0 55756 (cons 0 0 (cons 190704 0 (cons 0 0 (cons 0 260955 (cons 0 0 (cons 122136 0 nil))))))) <|
  .cons 0 5 (cons 3452 0 (cons 0 0 (cons 0 34127 (cons 0 0 (cons 39382 0 (cons 0 0 (cons 0 8361 nil))))))) <|
  .cons 1 1 (cons 0 32784 (cons 0 0 (cons 121375 0 (cons 0 0 (cons 0 104922 (cons 0 0 (cons 19575 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 975562 (cons 0 0 (cons 4468751 0 (cons 0 0 (cons 0 5830692 (cons 0 0 (cons 2336848 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 923080 0 (cons 0 0 (cons 0 2971892 (cons 0 0 (cons 4581021 0 (cons 0 0 (cons 0 2417967 nil)))))))) <|
  .cons 1 4 (cons 0 3452 (cons 0 0 (cons 34127 0 (cons 0 0 (cons 0 39382 (cons 0 0 (cons 8361 0 nil))))))) <|
  .cons 1 5 (cons 0 55756 (cons 0 0 (cons 190704 0 (cons 0 0 (cons 0 260955 (cons 0 0 (cons 122136 0 nil))))))) <|
  .cons 2 2 (cons 0 154200 (cons 0 0 (cons 0 3479249 (cons 0 0 (cons 15887309 0 (cons 0 0 (cons 0 9673871 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 660916 0 (cons 0 0 (cons 0 1965107 (cons 0 0 (cons 1236624 0 (cons 0 0 (cons 0 1270 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 51405 0 (cons 0 0 (cons 0 143090 (cons 0 0 (cons 196990 0 (cons 0 0 (cons 0 96998 nil)))))))) <|
  .cons 3 3 (cons 0 154200 (cons 0 0 (cons 0 3479249 (cons 0 0 (cons 15887309 0 (cons 0 0 (cons 0 9673871 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 51405 (cons 0 0 (cons 143090 0 (cons 0 0 (cons 0 196990 (cons 0 0 (cons 96998 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 660916 0 (cons 0 0 (cons 0 1965107 (cons 0 0 (cons 1236624 0 (cons 0 0 (cons 0 1270 nil)))))))) <|
  .cons 4 4 (cons 0 37291 (cons 0 0 (cons 95094 0 (cons 0 0 (cons 0 54160 (cons 0 0 (cons 22642 0 nil))))))) <|
  .cons 5 5 (cons 0 37291 (cons 0 0 (cons 95094 0 (cons 0 0 (cons 0 54160 (cons 0 0 (cons 22642 0 nil))))))) <|
  .nil

noncomputable def m2i5_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m2i5_x : Row := (cons 3387392 0 nil)
noncomputable def m2i5_p : Row := (cons 52928 0 nil)

theorem m2i5_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m2i5_t m2i5_x m2i5_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i5_1 : checkHigh 320 8 2 36 (cst 1040 0) 256 14 [24, 27, 22, 24, 20, 16, 18, 15, 12, 13, 10, 11, 12, 9, 9, 10, 4] m2i5_t m2i5_x m2i5_p m2i5 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i5_2 : checkHigh 320 8 2 68 (cst 4368 0) 256 14 [24, 27, 30, 33, 36, 30, 18, 15, 12, 9, 9, 9, 4] m2i5_t m2i5_x m2i5_p m2i5 = true := by decide +kernel

theorem m2i5_pos {a : ℝ} (h1 : (9 / 2 : ℝ) ≤ a) (h2 : a ≤ (17 / 2 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 36) (H := 16) (pipeNums_of_ok m2i5_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i5_1 m2i5_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
