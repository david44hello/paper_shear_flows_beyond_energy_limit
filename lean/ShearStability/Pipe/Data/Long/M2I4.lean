-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 2, interval 4
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m2i4 : Form :=
  .cons 0 0 (cons 0 55983 (cons 0 0 (cons 364699 0 (cons 0 0 (cons 0 576652 (cons 0 0 (cons 282248 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 626014 0 (cons 0 0 (cons 0 306557 (cons 0 0 (cons 0 1395694 (cons 0 0 (cons 1296267 0 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 2257656 0 (cons 0 0 (cons 0 9377178 (cons 0 0 (cons 10969262 0 (cons 0 0 (cons 0 3826564 nil)))))))) <|
  .cons 0 4 (cons 0 77325 (cons 0 0 (cons 138279 0 (cons 0 0 (cons 50418 0 (cons 0 0 (cons 0 126227 nil))))))) <|
  .cons 0 5 (cons 792 0 (cons 0 0 (cons 0 8364 (cons 0 0 (cons 0 62017 (cons 0 0 (cons 69429 0 nil))))))) <|
  .cons 1 1 (cons 0 55983 (cons 0 0 (cons 364699 0 (cons 0 0 (cons 0 576652 (cons 0 0 (cons 282248 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 2257656 (cons 0 0 (cons 9377178 0 (cons 0 0 (cons 0 10969262 (cons 0 0 (cons 3826564 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 626014 0 (cons 0 0 (cons 0 306557 (cons 0 0 (cons 0 1395694 (cons 0 0 (cons 1296267 0 nil)))))))) <|
  .cons 1 4 (cons 0 792 (cons 0 0 (cons 8364 0 (cons 0 0 (cons 62017 0 (cons 0 0 (cons 0 69429 nil))))))) <|
  .cons 1 5 (cons 0 77325 (cons 0 0 (cons 138279 0 (cons 0 0 (cons 50418 0 (cons 0 0 (cons 0 126227 nil))))))) <|
  .cons 2 2 (cons 2138261 0 (cons 0 0 (cons 0 7086787 (cons 0 0 (cons 11659618 0 (cons 0 0 (cons 0 3590125 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 274916 0 (cons 0 0 (cons 0 1690265 (cons 0 0 (cons 3061385 0 (cons 0 0 (cons 0 1771605 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 464660 0 (cons 0 0 (cons 0 2330740 (cons 0 0 (cons 2457849 0 (cons 0 0 (cons 0 569575 nil)))))))) <|
  .cons 3 3 (cons 2138261 0 (cons 0 0 (cons 0 7086787 (cons 0 0 (cons 11659618 0 (cons 0 0 (cons 0 3590125 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 464660 (cons 0 0 (cons 2330740 0 (cons 0 0 (cons 0 2457849 (cons 0 0 (cons 569575 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 274916 0 (cons 0 0 (cons 0 1690265 (cons 0 0 (cons 3061385 0 (cons 0 0 (cons 0 1771605 nil)))))))) <|
  .cons 4 4 (cons 0 59777 (cons 0 0 (cons 212877 0 (cons 0 0 (cons 0 264457 (cons 0 0 (cons 151936 0 nil))))))) <|
  .cons 5 5 (cons 0 59777 (cons 0 0 (cons 212877 0 (cons 0 0 (cons 0 264457 (cons 0 0 (cons 151936 0 nil))))))) <|
  .nil

noncomputable def m2i4_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m2i4_x : Row := (cons 3387392 0 nil)
noncomputable def m2i4_p : Row := (cons 52928 0 nil)

theorem m2i4_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m2i4_t m2i4_x m2i4_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i4_1 : checkHigh 320 8 2 20 (cst 336 0) 256 14 [9, 9, 9, 9, 9, 9, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 13, 11, 6, 3] m2i4_t m2i4_x m2i4_p m2i4 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i4_2 : checkHigh 320 8 2 36 (cst 1232 0) 256 14 [9, 9, 9, 13, 14, 21, 23, 18, 20, 22, 18, 15, 12, 9, 6, 6, 6, 6, 6, 6, 6, 2] m2i4_t m2i4_x m2i4_p m2i4 = true := by decide +kernel

theorem m2i4_pos {a : ℝ} (h1 : (5 / 2 : ℝ) ≤ a) (h2 : a ≤ (9 / 2 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 20) (H := 8) (pipeNums_of_ok m2i4_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i4_1 m2i4_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
