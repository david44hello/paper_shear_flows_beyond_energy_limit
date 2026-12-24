-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 2, interval 3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m2i3 : Form :=
  .cons 0 0 (cons 0 2546747 (cons 0 0 (cons 10277909 0 (cons 0 0 (cons 0 10589469 (cons 0 0 (cons 3077785 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 57804566 0 (cons 0 0 (cons 0 181346911 (cons 0 0 (cons 269220596 0 (cons 0 0 (cons 0 138519739 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 79151042 0 (cons 0 0 (cons 0 349654940 (cons 0 0 (cons 442201708 0 (cons 0 0 (cons 0 171621294 nil)))))))) <|
  .cons 0 4 (cons 0 3964912 (cons 0 0 (cons 14039519 0 (cons 0 0 (cons 0 18974001 (cons 0 0 (cons 8633341 0 nil))))))) <|
  .cons 0 5 (cons 281128 0 (cons 0 0 (cons 0 2202749 (cons 0 0 (cons 1860851 0 (cons 0 0 (cons 98832 0 nil))))))) <|
  .cons 1 1 (cons 0 2546747 (cons 0 0 (cons 10277909 0 (cons 0 0 (cons 0 10589469 (cons 0 0 (cons 3077785 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 79151042 (cons 0 0 (cons 349654940 0 (cons 0 0 (cons 0 442201708 (cons 0 0 (cons 171621294 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 57804566 0 (cons 0 0 (cons 0 181346911 (cons 0 0 (cons 269220596 0 (cons 0 0 (cons 0 138519739 nil)))))))) <|
  .cons 1 4 (cons 0 281128 (cons 0 0 (cons 2202749 0 (cons 0 0 (cons 0 1860851 (cons 0 0 (cons 0 98832 nil))))))) <|
  .cons 1 5 (cons 0 3964912 (cons 0 0 (cons 14039519 0 (cons 0 0 (cons 0 18974001 (cons 0 0 (cons 8633341 0 nil))))))) <|
  .cons 2 2 (cons 0 1531441 (cons 0 0 (cons 0 296436510 (cons 0 0 (cons 1123075414 0 (cons 0 0 (cons 0 666719682 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 45562328 0 (cons 0 0 (cons 0 141495285 (cons 0 0 (cons 106255508 0 (cons 0 0 (cons 0 14796241 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 7079164 (cons 0 0 (cons 9209131 0 (cons 0 0 (cons 0 974292 (cons 0 0 (cons 0 291524 nil)))))))) <|
  .cons 3 3 (cons 0 1531441 (cons 0 0 (cons 0 296436510 (cons 0 0 (cons 1123075414 0 (cons 0 0 (cons 0 666719682 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 7079164 0 (cons 0 0 (cons 0 9209131 (cons 0 0 (cons 974292 0 (cons 0 0 (cons 291524 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 45562328 0 (cons 0 0 (cons 0 141495285 (cons 0 0 (cons 106255508 0 (cons 0 0 (cons 0 14796241 nil)))))))) <|
  .cons 4 4 (cons 0 2727824 (cons 0 0 (cons 6036181 0 (cons 0 0 (cons 0 1099368 (cons 0 0 (cons 0 542664 nil))))))) <|
  .cons 5 5 (cons 0 2727824 (cons 0 0 (cons 6036181 0 (cons 0 0 (cons 0 1099368 (cons 0 0 (cons 0 542664 nil))))))) <|
  .nil

noncomputable def m2i3_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m2i3_x : Row := (cons 70789824 0 nil)
noncomputable def m2i3_p : Row := (cons 1106091 0 nil)

theorem m2i3_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m2i3_t m2i3_x m2i3_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i3_1 : checkHigh 20480 8 2 32 (cst 768 0) 256 14 [24, 20, 22, 18, 20, 16, 18, 15, 16, 13, 10, 11, 9, 9, 9, 9, 9, 8] m2i3_t m2i3_x m2i3_p m2i3 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i3_2 : checkHigh 20480 8 2 64 (cst 3840 0) 256 14 [18, 20, 30, 33, 36, 30, 24, 15, 12, 9, 9, 9, 8, 3] m2i3_t m2i3_x m2i3_p m2i3 = true := by decide +kernel

theorem m2i3_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (8 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 16) (pipeNums_of_ok m2i3_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i3_1 m2i3_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
