-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 1, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.One

open ShearStability.Tube Row

noncomputable def m1i0 : Form :=
  .cons 0 0 (cons 23306 0 (cons 0 0 (cons 30926 0 (cons 0 0 (cons 0 20898 (cons 0 0 (cons 0 18202 nil))))))) <|
  .cons 0 2 (cons 110776 0 (cons 0 0 (cons 715472 0 (cons 0 0 (cons 0 172083 (cons 0 0 (cons 0 341065 nil))))))) <|
  .cons 0 3 (cons 488522 0 (cons 0 0 (cons 0 3335845 (cons 0 0 (cons 5393319 0 (cons 0 0 (cons 0 2565887 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 21873 (cons 0 0 (cons 0 5066 (cons 0 0 (cons 39989 0 (cons 0 0 (cons 0 22120 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 19036 0 (cons 0 0 (cons 0 168264 (cons 0 0 (cons 315427 0 (cons 0 0 (cons 0 167202 nil)))))))) <|
  .cons 1 1 (cons 23306 0 (cons 0 0 (cons 30926 0 (cons 0 0 (cons 0 20898 (cons 0 0 (cons 0 18202 nil))))))) <|
  .cons 1 2 (cons 0 488522 (cons 0 0 (cons 3335845 0 (cons 0 0 (cons 0 5393319 (cons 0 0 (cons 2565887 0 nil))))))) <|
  .cons 1 3 (cons 110776 0 (cons 0 0 (cons 715472 0 (cons 0 0 (cons 0 172083 (cons 0 0 (cons 0 341065 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 19036 (cons 0 0 (cons 168264 0 (cons 0 0 (cons 0 315427 (cons 0 0 (cons 167202 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 21873 (cons 0 0 (cons 0 5066 (cons 0 0 (cons 39989 0 (cons 0 0 (cons 0 22120 nil)))))))) <|
  .cons 2 2 (cons 101682 0 (cons 0 0 (cons 1389320 0 (cons 0 0 (cons 4709513 0 (cons 0 0 (cons 0 2123720 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 178595 0 (cons 0 0 (cons 0 848051 (cons 0 0 (cons 703942 0 (cons 0 0 (cons 0 151702 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 110137 (cons 0 0 (cons 0 23609 (cons 0 0 (cons 1172396 0 (cons 0 0 (cons 0 1032512 nil)))))))) <|
  .cons 3 3 (cons 101682 0 (cons 0 0 (cons 1389320 0 (cons 0 0 (cons 4709513 0 (cons 0 0 (cons 0 2123720 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 110137 0 (cons 0 0 (cons 23609 0 (cons 0 0 (cons 0 1172396 (cons 0 0 (cons 1032512 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 178595 0 (cons 0 0 (cons 0 848051 (cons 0 0 (cons 703942 0 (cons 0 0 (cons 0 151702 nil)))))))) <|
  .cons 4 4 (cons 0 5004 (cons 0 0 (cons 23169 0 (cons 0 0 (cons 0 35769 (cons 0 0 (cons 27464 0 nil))))))) <|
  .cons 5 5 (cons 0 5004 (cons 0 0 (cons 23169 0 (cons 0 0 (cons 0 35769 (cons 0 0 (cons 27464 0 nil))))))) <|
  .nil

noncomputable def m1i0_t : Row := (cons 0 0 (cons 0 13549568 nil))
noncomputable def m1i0_x : Row := (cons 2752256 0 nil)
noncomputable def m1i0_p : Row := (cons 10751 0 nil)

theorem m1i0_n : numsOk 20 16 10 827 (2 ^ 21) tB (cst 53248 0) (cst 53248 0) m1i0_t m1i0_x m1i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i0_1 : checkOne 20 16 40 (cst 1599 0) 256 14 [9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 4, 4, 3, 3, 2, 2, 2, 1] m1i0_t m1i0_x m1i0_p m1i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i0_2 : checkOne 20 16 42 (cst 1763 0) 256 14 [33, 20, 22, 18, 20, 16, 13, 10, 11, 9, 6, 6, 6, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] m1i0_t m1i0_x m1i0_p m1i0 = true := by decide +kernel

theorem m1i0_pos {a : ℝ} (h1 : (5 / 2 : ℝ) ≤ a) (h2 : a ≤ (21 / 8 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 40) (H := 1) (pipeNums_of_ok m1i0_n (by norm_num) (by norm_num) (by norm_num)) m1i0_1 m1i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.One
