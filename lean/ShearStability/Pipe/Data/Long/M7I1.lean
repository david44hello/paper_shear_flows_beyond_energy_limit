-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 7, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m7i1 : Form :=
  .cons 0 0 (cons 0 23562 (cons 0 0 (cons 22331 0 (cons 0 0 (cons 55134 0 (cons 0 0 (cons 0 52016 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1316521 0 (cons 0 0 (cons 0 5200442 (cons 0 0 (cons 7509937 0 (cons 0 0 (cons 0 3552188 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 360065 0 (cons 0 0 (cons 0 1275679 (cons 0 0 (cons 1332906 0 (cons 0 0 (cons 0 416971 nil)))))))) <|
  .cons 0 4 (cons 0 110288 (cons 0 0 (cons 352343 0 (cons 0 0 (cons 0 472049 (cons 0 0 (cons 221848 0 nil))))))) <|
  .cons 0 5 (cons 1125 0 (cons 0 0 (cons 0 6173 (cons 0 0 (cons 4337 0 (cons 0 0 (cons 767 0 nil))))))) <|
  .cons 1 1 (cons 0 23562 (cons 0 0 (cons 22331 0 (cons 0 0 (cons 55134 0 (cons 0 0 (cons 0 52016 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 360065 (cons 0 0 (cons 1275679 0 (cons 0 0 (cons 0 1332906 (cons 0 0 (cons 416971 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1316521 0 (cons 0 0 (cons 0 5200442 (cons 0 0 (cons 7509937 0 (cons 0 0 (cons 0 3552188 nil)))))))) <|
  .cons 1 4 (cons 0 1125 (cons 0 0 (cons 6173 0 (cons 0 0 (cons 0 4337 (cons 0 0 (cons 0 767 nil))))))) <|
  .cons 1 5 (cons 0 110288 (cons 0 0 (cons 352343 0 (cons 0 0 (cons 0 472049 (cons 0 0 (cons 221848 0 nil))))))) <|
  .cons 2 2 (cons 0 350060 (cons 0 0 (cons 0 3770231 (cons 0 0 (cons 9207771 0 (cons 0 0 (cons 0 2776417 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 417250 0 (cons 0 0 (cons 0 858341 (cons 0 0 (cons 0 597719 (cons 0 0 (cons 878580 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 16662 (cons 0 0 (cons 1141537 0 (cons 0 0 (cons 0 2206232 (cons 0 0 (cons 1083628 0 nil)))))))) <|
  .cons 3 3 (cons 0 350060 (cons 0 0 (cons 0 3770231 (cons 0 0 (cons 9207771 0 (cons 0 0 (cons 0 2776417 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 16662 0 (cons 0 0 (cons 0 1141537 (cons 0 0 (cons 2206232 0 (cons 0 0 (cons 0 1083628 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 417250 0 (cons 0 0 (cons 0 858341 (cons 0 0 (cons 0 597719 (cons 0 0 (cons 878580 0 nil)))))))) <|
  .cons 4 4 (cons 0 39848 (cons 0 0 (cons 27444 0 (cons 0 0 (cons 56590 0 (cons 0 0 (cons 0 9389 nil))))))) <|
  .cons 5 5 (cons 0 39848 (cons 0 0 (cons 27444 0 (cons 0 0 (cons 56590 0 (cons 0 0 (cons 0 9389 nil))))))) <|
  .nil

noncomputable def m7i1_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m7i1_x : Row := (cons 3387392 0 nil)
noncomputable def m7i1_p : Row := (cons 52928 0 nil)

theorem m7i1_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m7i1_t m7i1_x m7i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m7i1_1 : checkHigh 320 8 7 32 (cst 448 0) 256 14 [60, 50, 31, 25, 20, 16, 13, 10, 11, 8, 6, 4, 2] m7i1_t m7i1_x m7i1_p m7i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m7i1_2 : checkHigh 320 8 7 80 (cst 5824 0) 256 14 [60, 50, 42, 26, 21, 12, 13, 10, 8, 7, 5, 2] m7i1_t m7i1_x m7i1_p m7i1 = true := by decide +kernel

theorem m7i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((7 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m7i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m7i1_1 m7i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
