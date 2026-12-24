-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n0 : Form :=
  .cons 0 0 (cons 43891 0 (cons 0 0 (cons 0 125507 (cons 0 0 (cons 498078 0 (cons 0 0 (cons 0 366341 nil))))))) <|
  .cons 0 2 (cons 3981 0 (cons 0 0 (cons 0 232720 (cons 0 0 (cons 1021763 0 (cons 0 0 (cons 0 785837 nil))))))) <|
  .cons 0 3 (cons 293361 0 (cons 0 0 (cons 0 4538769 (cons 0 0 (cons 5951234 0 (cons 0 0 (cons 0 1677118 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 15262 0 (cons 0 0 (cons 0 139589 (cons 0 0 (cons 37997 0 (cons 0 0 (cons 61995 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 13586 0 (cons 0 0 (cons 0 59582 (cons 0 0 (cons 65484 0 (cons 0 0 (cons 0 18809 nil)))))))) <|
  .cons 1 1 (cons 43891 0 (cons 0 0 (cons 0 125507 (cons 0 0 (cons 498078 0 (cons 0 0 (cons 0 366341 nil))))))) <|
  .cons 1 2 (cons 0 293361 (cons 0 0 (cons 4538769 0 (cons 0 0 (cons 0 5951234 (cons 0 0 (cons 1677118 0 nil))))))) <|
  .cons 1 3 (cons 3981 0 (cons 0 0 (cons 0 232720 (cons 0 0 (cons 1021763 0 (cons 0 0 (cons 0 785837 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 13586 (cons 0 0 (cons 59582 0 (cons 0 0 (cons 0 65484 (cons 0 0 (cons 18809 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 15262 0 (cons 0 0 (cons 0 139589 (cons 0 0 (cons 37997 0 (cons 0 0 (cons 61995 0 nil)))))))) <|
  .cons 2 2 (cons 0 1124990 (cons 0 0 (cons 4835117 0 (cons 0 0 (cons 0 3403969 (cons 0 0 (cons 2391136 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 42251 0 (cons 0 0 (cons 0 143768 (cons 0 0 (cons 0 12205 (cons 0 0 (cons 108045 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 415538 (cons 0 0 (cons 789530 0 (cons 0 0 (cons 0 467566 (cons 0 0 (cons 138787 0 nil)))))))) <|
  .cons 3 3 (cons 0 1124990 (cons 0 0 (cons 4835117 0 (cons 0 0 (cons 0 3403969 (cons 0 0 (cons 2391136 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 415538 0 (cons 0 0 (cons 0 789530 (cons 0 0 (cons 467566 0 (cons 0 0 (cons 0 138787 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 42251 0 (cons 0 0 (cons 0 143768 (cons 0 0 (cons 0 12205 (cons 0 0 (cons 108045 0 nil)))))))) <|
  .cons 4 4 (cons 0 8068 (cons 0 0 (cons 24100 0 (cons 0 0 (cons 15483 0 (cons 0 0 (cons 0 16579 nil))))))) <|
  .cons 5 5 (cons 0 8068 (cons 0 0 (cons 24100 0 (cons 0 0 (cons 15483 0 (cons 0 0 (cons 0 16579 nil))))))) <|
  .nil

noncomputable def n0_t : Row := (cons 0 0 (cons 0 16672768 nil))
noncomputable def n0_x : Row := nil
noncomputable def n0_p : Row := nil

theorem n0_n : numsOk 25 16 100 8141 (2 ^ 21) tB nil nil n0_t n0_x n0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n0_1 : checkOne 25 16 0 (cst 0 1) 512 14 [50, 42, 35, 39, 32, 27, 30, 24, 20, 16, 18, 15, 16, 13, 14, 15, 16, 13, 14, 15, 12, 13, 12, 11] n0_t n0_x n0_p n0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n0_2 : checkOne 25 16 2 (cst 3 0) 512 14 [50, 42, 35, 39, 32, 27, 30, 24, 20, 22, 18, 15, 16, 13, 14, 15, 16, 13, 14, 15, 12, 13, 12, 5] n0_t n0_x n0_p n0 = true := by decide +kernel

theorem n0_pos {a : ℝ} (h1 : (0 : ℝ) ≤ a) (h2 : a ≤ (1 / 8 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 0) (H := 1) (pipeNums_of_ok n0_n (by norm_num) (by norm_num) (by norm_num)) n0_1 n0_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n1 : Form :=
  .cons 0 0 (cons 75479 0 (cons 0 0 (cons 0 166484 (cons 0 0 (cons 630491 0 (cons 0 0 (cons 0 482678 nil))))))) <|
  .cons 0 2 (cons 30458 0 (cons 0 0 (cons 0 328904 (cons 0 0 (cons 1708409 0 (cons 0 0 (cons 0 1333606 nil))))))) <|
  .cons 0 3 (cons 508541 0 (cons 0 0 (cons 0 4992698 (cons 0 0 (cons 6949622 0 (cons 0 0 (cons 0 2478081 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 4157 (cons 0 0 (cons 0 123812 (cons 0 0 (cons 11461 0 (cons 0 0 (cons 87454 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 15660 0 (cons 0 0 (cons 0 74443 (cons 0 0 (cons 86890 0 (cons 0 0 (cons 0 27880 nil)))))))) <|
  .cons 1 1 (cons 75479 0 (cons 0 0 (cons 0 166484 (cons 0 0 (cons 630491 0 (cons 0 0 (cons 0 482678 nil))))))) <|
  .cons 1 2 (cons 0 508541 (cons 0 0 (cons 4992698 0 (cons 0 0 (cons 0 6949622 (cons 0 0 (cons 2478081 0 nil))))))) <|
  .cons 1 3 (cons 30458 0 (cons 0 0 (cons 0 328904 (cons 0 0 (cons 1708409 0 (cons 0 0 (cons 0 1333606 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 15660 (cons 0 0 (cons 74443 0 (cons 0 0 (cons 0 86890 (cons 0 0 (cons 27880 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 4157 (cons 0 0 (cons 0 123812 (cons 0 0 (cons 11461 0 (cons 0 0 (cons 87454 0 nil)))))))) <|
  .cons 2 2 (cons 0 760377 (cons 0 0 (cons 3551110 0 (cons 0 0 (cons 0 2289112 (cons 0 0 (cons 2172903 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 56760 0 (cons 0 0 (cons 0 199200 (cons 0 0 (cons 0 129971 (cons 0 0 (cons 243141 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 328415 (cons 0 0 (cons 795730 0 (cons 0 0 (cons 0 509147 (cons 0 0 (cons 80959 0 nil)))))))) <|
  .cons 3 3 (cons 0 760377 (cons 0 0 (cons 3551110 0 (cons 0 0 (cons 0 2289112 (cons 0 0 (cons 2172903 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 328415 0 (cons 0 0 (cons 0 795730 (cons 0 0 (cons 509147 0 (cons 0 0 (cons 0 80959 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 56760 0 (cons 0 0 (cons 0 199200 (cons 0 0 (cons 0 129971 (cons 0 0 (cons 243141 0 nil)))))))) <|
  .cons 4 4 (cons 0 8643 (cons 0 0 (cons 23884 0 (cons 0 0 (cons 19823 0 (cons 0 0 (cons 0 19458 nil))))))) <|
  .cons 5 5 (cons 0 8643 (cons 0 0 (cons 23884 0 (cons 0 0 (cons 19823 0 (cons 0 0 (cons 0 19458 nil))))))) <|
  .nil

noncomputable def n1_t : Row := (cons 0 0 (cons 0 16672768 nil))
noncomputable def n1_x : Row := nil
noncomputable def n1_p : Row := nil

theorem n1_n : numsOk 25 16 100 8141 (2 ^ 21) tB nil nil n1_t n1_x n1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n1_1 : checkOne 25 16 2 (cst 3 0) 512 14 [50, 42, 35, 29, 24, 27, 30, 24, 20, 16, 18, 15, 16, 13, 14, 15, 12, 13, 14, 11, 12, 13, 10, 11, 9, 9, 10] n1_t n1_x n1_p n1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n1_2 : checkOne 25 16 4 (cst 15 0) 512 14 [50, 42, 35, 29, 32, 27, 30, 24, 20, 16, 18, 15, 12, 13, 14, 11, 12, 13, 14, 11, 12, 13, 10, 11, 9, 9, 10] n1_t n1_x n1_p n1 = true := by decide +kernel

theorem n1_pos {a : ℝ} (h1 : (1 / 8 : ℝ) ≤ a) (h2 : a ≤ (1 / 4 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 2) (H := 1) (pipeNums_of_ok n1_n (by norm_num) (by norm_num) (by norm_num)) n1_1 n1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n2 : Form :=
  .cons 0 0 (cons 89656 0 (cons 0 0 (cons 0 155613 (cons 0 0 (cons 625891 0 (cons 0 0 (cons 0 502260 nil))))))) <|
  .cons 0 2 (cons 61404 0 (cons 0 0 (cons 0 271803 (cons 0 0 (cons 1875584 0 (cons 0 0 (cons 0 1516521 nil))))))) <|
  .cons 0 3 (cons 612863 0 (cons 0 0 (cons 0 5207460 (cons 0 0 (cons 7696269 0 (cons 0 0 (cons 0 3136886 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 24826 (cons 0 0 (cons 0 81139 (cons 0 0 (cons 0 25612 (cons 0 0 (cons 101445 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 14079 0 (cons 0 0 (cons 0 73416 (cons 0 0 (cons 100753 0 (cons 0 0 (cons 0 41950 nil)))))))) <|
  .cons 1 1 (cons 89656 0 (cons 0 0 (cons 0 155613 (cons 0 0 (cons 625891 0 (cons 0 0 (cons 0 502260 nil))))))) <|
  .cons 1 2 (cons 0 612863 (cons 0 0 (cons 5207460 0 (cons 0 0 (cons 0 7696269 (cons 0 0 (cons 3136886 0 nil))))))) <|
  .cons 1 3 (cons 61404 0 (cons 0 0 (cons 0 271803 (cons 0 0 (cons 1875584 0 (cons 0 0 (cons 0 1516521 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 14079 (cons 0 0 (cons 73416 0 (cons 0 0 (cons 0 100753 (cons 0 0 (cons 41950 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 24826 (cons 0 0 (cons 0 81139 (cons 0 0 (cons 0 25612 (cons 0 0 (cons 101445 0 nil)))))))) <|
  .cons 2 2 (cons 0 570327 (cons 0 0 (cons 2691475 0 (cons 0 0 (cons 0 525787 (cons 0 0 (cons 1148852 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 53417 0 (cons 0 0 (cons 0 214448 (cons 0 0 (cons 0 188768 (cons 0 0 (cons 295869 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 263263 (cons 0 0 (cons 731672 0 (cons 0 0 (cons 0 424417 (cons 0 0 (cons 0 10231 nil)))))))) <|
  .cons 3 3 (cons 0 570327 (cons 0 0 (cons 2691475 0 (cons 0 0 (cons 0 525787 (cons 0 0 (cons 1148852 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 263263 0 (cons 0 0 (cons 0 731672 (cons 0 0 (cons 424417 0 (cons 0 0 (cons 10231 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 53417 0 (cons 0 0 (cons 0 214448 (cons 0 0 (cons 0 188768 (cons 0 0 (cons 295869 0 nil)))))))) <|
  .cons 4 4 (cons 0 8366 (cons 0 0 (cons 22438 0 (cons 0 0 (cons 21132 0 (cons 0 0 (cons 0 19438 nil))))))) <|
  .cons 5 5 (cons 0 8366 (cons 0 0 (cons 22438 0 (cons 0 0 (cons 21132 0 (cons 0 0 (cons 0 19438 nil))))))) <|
  .nil

noncomputable def n2_t : Row := (cons 0 0 (cons 0 16672768 nil))
noncomputable def n2_x : Row := nil
noncomputable def n2_p : Row := nil

theorem n2_n : numsOk 25 16 100 8141 (2 ^ 21) tB nil nil n2_t n2_x n2_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n2_1 : checkOne 25 16 4 (cst 15 0) 512 14 [37, 30, 33, 27, 22, 24, 27, 22, 24, 20, 16, 18, 15, 12, 13, 14, 11, 12, 13, 14, 11, 12, 13, 14, 11, 12, 9, 9, 9, 8] n2_t n2_x n2_p n2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n2_2 : checkOne 25 16 6 (cst 35 0) 512 14 [50, 31, 34, 28, 31, 25, 27, 30, 24, 20, 16, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 3] n2_t n2_x n2_p n2 = true := by decide +kernel

theorem n2_pos {a : ℝ} (h1 : (1 / 4 : ℝ) ≤ a) (h2 : a ≤ (3 / 8 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 4) (H := 1) (pipeNums_of_ok n2_n (by norm_num) (by norm_num) (by norm_num)) n2_1 n2_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
