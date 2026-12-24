-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 3, interval 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m3i0 : Form :=
  .cons 0 0 (cons 0 56591 (cons 0 0 (cons 234870 0 (cons 0 0 (cons 0 284053 (cons 0 0 (cons 112968 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 0 341862 (cons 0 0 (cons 1470297 0 (cons 0 0 (cons 0 1639949 (cons 0 0 (cons 575818 0 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 1665880 0 (cons 0 0 (cons 0 8548300 (cons 0 0 (cons 10922341 0 (cons 0 0 (cons 0 4013510 nil)))))))) <|
  .cons 0 4 (cons 0 42135 (cons 0 0 (cons 38107 0 (cons 0 0 (cons 116988 0 (cons 0 0 (cons 0 124568 nil))))))) <|
  .cons 0 5 (cons 902 0 (cons 0 0 (cons 0 103065 (cons 0 0 (cons 191086 0 (cons 0 0 (cons 0 88858 nil))))))) <|
  .cons 1 1 (cons 0 56591 (cons 0 0 (cons 234870 0 (cons 0 0 (cons 0 284053 (cons 0 0 (cons 112968 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 1665880 (cons 0 0 (cons 8548300 0 (cons 0 0 (cons 0 10922341 (cons 0 0 (cons 4013510 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 0 341862 (cons 0 0 (cons 1470297 0 (cons 0 0 (cons 0 1639949 (cons 0 0 (cons 575818 0 nil)))))))) <|
  .cons 1 4 (cons 0 902 (cons 0 0 (cons 103065 0 (cons 0 0 (cons 0 191086 (cons 0 0 (cons 88858 0 nil))))))) <|
  .cons 1 5 (cons 0 42135 (cons 0 0 (cons 38107 0 (cons 0 0 (cons 116988 0 (cons 0 0 (cons 0 124568 nil))))))) <|
  .cons 2 2 (cons 0 1363321 (cons 0 0 (cons 0 1844146 (cons 0 0 (cons 11374217 0 (cons 0 0 (cons 0 5734510 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 275229 (cons 0 0 (cons 0 288921 (cons 0 0 (cons 1355703 0 (cons 0 0 (cons 0 841742 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 135114 (cons 0 0 (cons 0 1481805 (cons 0 0 (cons 3030531 0 (cons 0 0 (cons 0 1391220 nil)))))))) <|
  .cons 3 3 (cons 0 1363321 (cons 0 0 (cons 0 1844146 (cons 0 0 (cons 11374217 0 (cons 0 0 (cons 0 5734510 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 135114 0 (cons 0 0 (cons 1481805 0 (cons 0 0 (cons 0 3030531 (cons 0 0 (cons 1391220 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 275229 (cons 0 0 (cons 0 288921 (cons 0 0 (cons 1355703 0 (cons 0 0 (cons 0 841742 nil)))))))) <|
  .cons 4 4 (cons 0 65090 (cons 0 0 (cons 200437 0 (cons 0 0 (cons 0 233818 (cons 0 0 (cons 141874 0 nil))))))) <|
  .cons 5 5 (cons 0 65090 (cons 0 0 (cons 200437 0 (cons 0 0 (cons 0 233818 (cons 0 0 (cons 141874 0 nil))))))) <|
  .nil

noncomputable def m3i0_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m3i0_x : Row := (cons 3387392 0 nil)
noncomputable def m3i0_p : Row := (cons 52928 0 nil)

theorem m3i0_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m3i0_t m3i0_x m3i0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m3i0_1 : checkHigh 320 8 3 0 (cst 0 256) 256 14 [13, 14, 15, 12, 13, 10, 11, 12, 9, 13, 14, 11, 12, 9, 9, 9, 9, 9, 13, 10, 11, 9, 6, 3] m3i0_t m3i0_x m3i0_p m3i0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m3i0_2 : checkHigh 320 8 3 32 (cst 768 0) 256 14 [13, 14, 15, 16, 24, 27, 30, 24, 15, 12, 13, 10, 8, 6, 6, 6, 6, 8, 3] m3i0_t m3i0_x m3i0_p m3i0 = true := by decide +kernel

theorem m3i0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (4 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((3 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 0) (H := 16) (pipeNums_of_ok m3i0_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m3i0_1 m3i0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
