-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 4, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m4i1 : Form :=
  .cons 0 0 (cons 0 36252 (cons 0 0 (cons 108793 0 (cons 0 0 (cons 0 76150 (cons 0 0 (cons 5575 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1119621 0 (cons 0 0 (cons 0 4212318 (cons 0 0 (cons 6362001 0 (cons 0 0 (cons 0 3192795 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 1000360 0 (cons 0 0 (cons 0 4156509 (cons 0 0 (cons 5113446 0 (cons 0 0 (cons 0 1956618 nil)))))))) <|
  .cons 0 4 (cons 0 70222 (cons 0 0 (cons 209220 0 (cons 0 0 (cons 0 277093 (cons 0 0 (cons 133339 0 nil))))))) <|
  .cons 0 5 (cons 4812 0 (cons 0 0 (cons 0 21514 (cons 0 0 (cons 12869 0 (cons 0 0 (cons 4045 0 nil))))))) <|
  .cons 1 1 (cons 0 36252 (cons 0 0 (cons 108793 0 (cons 0 0 (cons 0 76150 (cons 0 0 (cons 5575 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 1000360 (cons 0 0 (cons 4156509 0 (cons 0 0 (cons 0 5113446 (cons 0 0 (cons 1956618 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1119621 0 (cons 0 0 (cons 0 4212318 (cons 0 0 (cons 6362001 0 (cons 0 0 (cons 0 3192795 nil)))))))) <|
  .cons 1 4 (cons 0 4812 (cons 0 0 (cons 21514 0 (cons 0 0 (cons 0 12869 (cons 0 0 (cons 0 4045 nil))))))) <|
  .cons 1 5 (cons 0 70222 (cons 0 0 (cons 209220 0 (cons 0 0 (cons 0 277093 (cons 0 0 (cons 133339 0 nil))))))) <|
  .cons 2 2 (cons 0 219791 (cons 0 0 (cons 0 6521575 (cons 0 0 (cons 20387449 0 (cons 0 0 (cons 0 11324196 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 433100 0 (cons 0 0 (cons 0 1008131 (cons 0 0 (cons 0 230932 (cons 0 0 (cons 712204 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 222389 0 (cons 0 0 (cons 0 294290 (cons 0 0 (cons 2926 0 (cons 0 0 (cons 75541 0 nil)))))))) <|
  .cons 3 3 (cons 0 219791 (cons 0 0 (cons 0 6521575 (cons 0 0 (cons 20387449 0 (cons 0 0 (cons 0 11324196 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 222389 (cons 0 0 (cons 294290 0 (cons 0 0 (cons 0 2926 (cons 0 0 (cons 0 75541 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 433100 0 (cons 0 0 (cons 0 1008131 (cons 0 0 (cons 0 230932 (cons 0 0 (cons 712204 0 nil)))))))) <|
  .cons 4 4 (cons 0 41197 (cons 0 0 (cons 39856 0 (cons 0 0 (cons 70338 0 (cons 0 0 (cons 0 40532 nil))))))) <|
  .cons 5 5 (cons 0 41197 (cons 0 0 (cons 39856 0 (cons 0 0 (cons 70338 0 (cons 0 0 (cons 0 40532 nil))))))) <|
  .nil

noncomputable def m4i1_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m4i1_x : Row := (cons 3387392 0 nil)
noncomputable def m4i1_p : Row := (cons 52928 0 nil)

theorem m4i1_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m4i1_t m4i1_x m4i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m4i1_1 : checkHigh 320 8 4 32 (cst 448 0) 256 14 [45, 37, 30, 24, 20, 16, 13, 10, 11, 12, 9, 9, 9, 8, 3] m4i1_t m4i1_x m4i1_p m4i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m4i1_2 : checkHigh 320 8 4 80 (cst 5824 0) 256 14 [45, 50, 42, 35, 21, 17, 13, 10, 8, 8, 7] m4i1_t m4i1_x m4i1_p m4i1 = true := by decide +kernel

theorem m4i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((4 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m4i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m4i1_1 m4i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
