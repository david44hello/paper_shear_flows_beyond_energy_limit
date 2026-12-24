-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 7, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m7i0 : Form :=
  .cons 0 0 (cons 0 26522 (cons 0 0 (cons 31663 0 (cons 0 0 (cons 48881 0 (cons 0 0 (cons 0 48818 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 414266 0 (cons 0 0 (cons 0 1692211 (cons 0 0 (cons 2544234 0 (cons 0 0 (cons 0 1200924 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 493618 0 (cons 0 0 (cons 0 1732270 (cons 0 0 (cons 1765660 0 (cons 0 0 (cons 0 526377 nil)))))))) <|
  .cons 0 4 (cons 0 111715 (cons 0 0 (cons 373476 0 (cons 0 0 (cons 0 538383 (cons 0 0 (cons 254075 0 nil))))))) <|
  .cons 0 5 (cons 407 0 (cons 0 0 (cons 0 2103 (cons 0 0 (cons 469 0 (cons 0 0 (cons 1272 0 nil))))))) <|
  .cons 1 1 (cons 0 26522 (cons 0 0 (cons 31663 0 (cons 0 0 (cons 48881 0 (cons 0 0 (cons 0 48818 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 493618 (cons 0 0 (cons 1732270 0 (cons 0 0 (cons 0 1765660 (cons 0 0 (cons 526377 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 414266 0 (cons 0 0 (cons 0 1692211 (cons 0 0 (cons 2544234 0 (cons 0 0 (cons 0 1200924 nil)))))))) <|
  .cons 1 4 (cons 0 407 (cons 0 0 (cons 2103 0 (cons 0 0 (cons 0 469 (cons 0 0 (cons 0 1272 nil))))))) <|
  .cons 1 5 (cons 0 111715 (cons 0 0 (cons 373476 0 (cons 0 0 (cons 0 538383 (cons 0 0 (cons 254075 0 nil))))))) <|
  .cons 2 2 (cons 0 492467 (cons 0 0 (cons 0 1451923 (cons 0 0 (cons 1590424 0 (cons 0 0 (cons 2103157 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 248048 0 (cons 0 0 (cons 0 972612 (cons 0 0 (cons 800740 0 (cons 0 0 (cons 0 210522 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 15936 0 (cons 0 0 (cons 1079547 0 (cons 0 0 (cons 0 2197529 (cons 0 0 (cons 1104002 0 nil)))))))) <|
  .cons 3 3 (cons 0 492467 (cons 0 0 (cons 0 1451923 (cons 0 0 (cons 1590424 0 (cons 0 0 (cons 2103157 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 15936 (cons 0 0 (cons 0 1079547 (cons 0 0 (cons 2197529 0 (cons 0 0 (cons 0 1104002 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 248048 0 (cons 0 0 (cons 0 972612 (cons 0 0 (cons 800740 0 (cons 0 0 (cons 0 210522 nil)))))))) <|
  .cons 4 4 (cons 0 41879 (cons 0 0 (cons 8197 0 (cons 0 0 (cons 150220 0 (cons 0 0 (cons 0 66548 nil))))))) <|
  .cons 5 5 (cons 0 41879 (cons 0 0 (cons 8197 0 (cons 0 0 (cons 150220 0 (cons 0 0 (cons 0 66548 nil))))))) <|
  .nil

noncomputable def m7i0_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m7i0_x : Row := (cons 3387392 0 nil)
noncomputable def m7i0_p : Row := (cons 52928 0 nil)

theorem m7i0_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m7i0_t m7i0_x m7i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m7i0_1 : checkHigh 320 8 7 0 (cst 0 256) 256 14 [60, 50, 31, 25, 20, 16, 13, 14, 11, 9, 7] m7i0_t m7i0_x m7i0_p m7i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m7i0_2 : checkHigh 320 8 7 32 (cst 768 0) 256 14 [60, 50, 31, 25, 20, 16, 13, 10, 11, 8, 6, 6] m7i0_t m7i0_x m7i0_p m7i0 = true := by decide +kernel

theorem m7i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((7 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m7i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m7i0_1 m7i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
