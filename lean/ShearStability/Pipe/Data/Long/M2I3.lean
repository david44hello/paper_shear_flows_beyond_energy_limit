-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 2, interval 3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m2i3 : Form :=
  .cons 0 0 (cons 0 54515 (cons 0 0 (cons 400583 0 (cons 0 0 (cons 0 623378 (cons 0 0 (cons 312835 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 459108 0 (cons 0 0 (cons 15062 0 (cons 0 0 (cons 0 1008529 (cons 0 0 (cons 840393 0 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 2510053 0 (cons 0 0 (cons 0 10670990 (cons 0 0 (cons 12541144 0 (cons 0 0 (cons 0 4346596 nil)))))))) <|
  .cons 0 4 (cons 0 71617 (cons 0 0 (cons 30720 0 (cons 0 0 (cons 227734 0 (cons 0 0 (cons 0 221950 nil))))))) <|
  .cons 0 5 (cons 713 0 (cons 0 0 (cons 0 12933 (cons 0 0 (cons 0 21090 (cons 0 0 (cons 31643 0 nil))))))) <|
  .cons 1 1 (cons 0 54515 (cons 0 0 (cons 400583 0 (cons 0 0 (cons 0 623378 (cons 0 0 (cons 312835 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 2510053 (cons 0 0 (cons 10670990 0 (cons 0 0 (cons 0 12541144 (cons 0 0 (cons 4346596 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 459108 0 (cons 0 0 (cons 15062 0 (cons 0 0 (cons 0 1008529 (cons 0 0 (cons 840393 0 nil)))))))) <|
  .cons 1 4 (cons 0 713 (cons 0 0 (cons 12933 0 (cons 0 0 (cons 21090 0 (cons 0 0 (cons 0 31643 nil))))))) <|
  .cons 1 5 (cons 0 71617 (cons 0 0 (cons 30720 0 (cons 0 0 (cons 227734 0 (cons 0 0 (cons 0 221950 nil))))))) <|
  .cons 2 2 (cons 1977618 0 (cons 0 0 (cons 0 7893149 (cons 0 0 (cons 15071597 0 (cons 0 0 (cons 0 6189455 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 91153 0 (cons 0 0 (cons 0 1019347 (cons 0 0 (cons 1675118 0 (cons 0 0 (cons 0 931750 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 466584 0 (cons 0 0 (cons 0 2100826 (cons 0 0 (cons 2464088 0 (cons 0 0 (cons 0 787764 nil)))))))) <|
  .cons 3 3 (cons 1977618 0 (cons 0 0 (cons 0 7893149 (cons 0 0 (cons 15071597 0 (cons 0 0 (cons 0 6189455 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 466584 (cons 0 0 (cons 2100826 0 (cons 0 0 (cons 0 2464088 (cons 0 0 (cons 787764 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 91153 0 (cons 0 0 (cons 0 1019347 (cons 0 0 (cons 1675118 0 (cons 0 0 (cons 0 931750 nil)))))))) <|
  .cons 4 4 (cons 0 57245 (cons 0 0 (cons 200588 0 (cons 0 0 (cons 0 214072 (cons 0 0 (cons 116780 0 nil))))))) <|
  .cons 5 5 (cons 0 57245 (cons 0 0 (cons 200588 0 (cons 0 0 (cons 0 214072 (cons 0 0 (cons 116780 0 nil))))))) <|
  .nil

noncomputable def m2i3_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m2i3_x : Row := (cons 3387392 0 nil)
noncomputable def m2i3_p : Row := (cons 52928 0 nil)

theorem m2i3_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m2i3_t m2i3_x m2i3_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i3_1 : checkHigh 320 8 2 12 (cst 128 0) 256 14 [6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 6, 5, 2] m2i3_t m2i3_x m2i3_p m2i3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i3_2 : checkHigh 320 8 2 20 (cst 384 0) 256 14 [6, 6, 6, 9, 9, 9, 13, 14, 15, 16, 18, 15, 16, 18, 11, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 3] m2i3_t m2i3_x m2i3_p m2i3 = true := by decide +kernel

theorem m2i3_pos {a : ℝ} (h1 : (3 / 2 : ℝ) ≤ a) (h2 : a ≤ (5 / 2 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 12) (H := 4) (pipeNums_of_ok m2i3_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i3_1 m2i3_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
