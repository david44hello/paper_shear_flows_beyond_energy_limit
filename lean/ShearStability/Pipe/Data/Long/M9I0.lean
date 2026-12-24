-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 9, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m9i0 : Form :=
  .cons 0 0 (cons 0 27196 (cons 0 0 (cons 40152 0 (cons 0 0 (cons 19146 0 (cons 0 0 (cons 0 27751 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 370048 0 (cons 0 0 (cons 0 1336913 (cons 0 0 (cons 1747589 0 (cons 0 0 (cons 0 726097 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 291579 0 (cons 0 0 (cons 0 917282 (cons 0 0 (cons 806302 0 (cons 0 0 (cons 0 180146 nil)))))))) <|
  .cons 0 4 (cons 0 140724 (cons 0 0 (cons 436592 0 (cons 0 0 (cons 0 537461 (cons 0 0 (cons 217447 0 nil))))))) <|
  .cons 0 5 (cons 74 0 (cons 0 0 (cons 0 219 (cons 0 0 (cons 0 1185 (cons 0 0 (cons 1355 0 nil))))))) <|
  .cons 1 1 (cons 0 27196 (cons 0 0 (cons 40152 0 (cons 0 0 (cons 19146 0 (cons 0 0 (cons 0 27751 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 291579 (cons 0 0 (cons 917282 0 (cons 0 0 (cons 0 806302 (cons 0 0 (cons 180146 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 370048 0 (cons 0 0 (cons 0 1336913 (cons 0 0 (cons 1747589 0 (cons 0 0 (cons 0 726097 nil)))))))) <|
  .cons 1 4 (cons 0 74 (cons 0 0 (cons 219 0 (cons 0 0 (cons 1185 0 (cons 0 0 (cons 0 1355 nil))))))) <|
  .cons 1 5 (cons 0 140724 (cons 0 0 (cons 436592 0 (cons 0 0 (cons 0 537461 (cons 0 0 (cons 217447 0 nil))))))) <|
  .cons 2 2 (cons 0 539372 (cons 0 0 (cons 69931 0 (cons 0 0 (cons 0 3344543 (cons 0 0 (cons 5538840 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 237576 0 (cons 0 0 (cons 0 1059723 (cons 0 0 (cons 1334003 0 (cons 0 0 (cons 0 659166 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 79175 (cons 0 0 (cons 1479642 0 (cons 0 0 (cons 0 2720523 (cons 0 0 (cons 1321687 0 nil)))))))) <|
  .cons 3 3 (cons 0 539372 (cons 0 0 (cons 69931 0 (cons 0 0 (cons 0 3344543 (cons 0 0 (cons 5538840 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 79175 0 (cons 0 0 (cons 0 1479642 (cons 0 0 (cons 2720523 0 (cons 0 0 (cons 0 1321687 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 237576 0 (cons 0 0 (cons 0 1059723 (cons 0 0 (cons 1334003 0 (cons 0 0 (cons 0 659166 nil)))))))) <|
  .cons 4 4 (cons 0 42582 (cons 0 0 (cons 20419 0 (cons 0 0 (cons 65833 0 (cons 0 0 (cons 15679 0 nil))))))) <|
  .cons 5 5 (cons 0 42582 (cons 0 0 (cons 20419 0 (cons 0 0 (cons 65833 0 (cons 0 0 (cons 15679 0 nil))))))) <|
  .nil

noncomputable def m9i0_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m9i0_x : Row := (cons 3387392 0 nil)
noncomputable def m9i0_p : Row := (cons 52928 0 nil)

theorem m9i0_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m9i0_t m9i0_x m9i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m9i0_1 : checkHigh 320 8 9 0 (cst 0 256) 256 14 [81, 50, 31, 25, 20, 12, 13, 9, 8, 5, 2] m9i0_t m9i0_x m9i0_p m9i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m9i0_2 : checkHigh 320 8 9 32 (cst 768 0) 256 14 [81, 50, 31, 25, 20, 12, 9, 9, 9, 7, 3] m9i0_t m9i0_x m9i0_p m9i0 = true := by decide +kernel

theorem m9i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((9 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m9i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m9i0_1 m9i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
