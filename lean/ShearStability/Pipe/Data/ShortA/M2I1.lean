-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 2, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m2i1 : Form :=
  .cons 0 0 (cons 0 3422674 (cons 0 0 (cons 23593062 0 (cons 0 0 (cons 0 35240778 (cons 0 0 (cons 17237012 0 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 28241525 0 (cons 0 0 (cons 0 61390784 (cons 0 0 (cons 96041497 0 (cons 0 0 (cons 0 48779862 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 152586649 0 (cons 0 0 (cons 0 675041803 (cons 0 0 (cons 813646028 0 (cons 0 0 (cons 0 290163332 nil)))))))) <|
  .cons 0 4 (cons 0 4666455 (cons 0 0 (cons 2116874 0 (cons 0 0 (cons 16299200 0 (cons 0 0 (cons 0 15977032 nil))))))) <|
  .cons 0 5 (cons 48134 0 (cons 0 0 (cons 1126412 0 (cons 0 0 (cons 0 7778811 (cons 0 0 (cons 6551236 0 nil))))))) <|
  .cons 1 1 (cons 0 3422674 (cons 0 0 (cons 23593062 0 (cons 0 0 (cons 0 35240778 (cons 0 0 (cons 17237012 0 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 152586649 (cons 0 0 (cons 675041803 0 (cons 0 0 (cons 0 813646028 (cons 0 0 (cons 290163332 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 28241525 0 (cons 0 0 (cons 0 61390784 (cons 0 0 (cons 96041497 0 (cons 0 0 (cons 0 48779862 nil)))))))) <|
  .cons 1 4 (cons 0 48134 (cons 0 0 (cons 0 1126412 (cons 0 0 (cons 7778811 0 (cons 0 0 (cons 0 6551236 nil))))))) <|
  .cons 1 5 (cons 0 4666455 (cons 0 0 (cons 2116874 0 (cons 0 0 (cons 16299200 0 (cons 0 0 (cons 0 15977032 nil))))))) <|
  .cons 2 2 (cons 116121137 0 (cons 0 0 (cons 0 675429629 (cons 0 0 (cons 1424482831 0 (cons 0 0 (cons 0 699629171 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 8607678 0 (cons 0 0 (cons 0 58009731 (cons 0 0 (cons 72750928 0 (cons 0 0 (cons 0 32133437 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 27424932 0 (cons 0 0 (cons 0 140985143 (cons 0 0 (cons 171051227 0 (cons 0 0 (cons 0 55292370 nil)))))))) <|
  .cons 3 3 (cons 116121137 0 (cons 0 0 (cons 0 675429629 (cons 0 0 (cons 1424482831 0 (cons 0 0 (cons 0 699629171 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 27424932 (cons 0 0 (cons 140985143 0 (cons 0 0 (cons 0 171051227 (cons 0 0 (cons 55292370 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 8607678 0 (cons 0 0 (cons 0 58009731 (cons 0 0 (cons 72750928 0 (cons 0 0 (cons 0 32133437 nil)))))))) <|
  .cons 4 4 (cons 0 3713382 (cons 0 0 (cons 12306020 0 (cons 0 0 (cons 0 13683485 (cons 0 0 (cons 8010539 0 nil))))))) <|
  .cons 5 5 (cons 0 3713382 (cons 0 0 (cons 12306020 0 (cons 0 0 (cons 0 13683485 (cons 0 0 (cons 8010539 0 nil))))))) <|
  .nil

noncomputable def m2i1_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m2i1_x : Row := (cons 70789824 0 nil)
noncomputable def m2i1_p : Row := (cons 1106091 0 nil)

theorem m2i1_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m2i1_t m2i1_x m2i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i1_1 : checkHigh 20480 8 2 8 (cst 48 0) 256 14 [9, 9, 9, 9, 9, 13, 10, 11, 12, 9, 9, 9, 9, 13, 14, 11, 12, 9, 9, 13, 10, 11, 12, 11, 4] m2i1_t m2i1_x m2i1_p m2i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2i1_2 : checkHigh 20480 8 2 16 (cst 240 0) 256 14 [9, 9, 9, 9, 13, 14, 15, 16, 18, 15, 16, 18, 15, 12, 13, 10, 11, 9, 9, 9, 7] m2i1_t m2i1_x m2i1_p m2i1 = true := by decide +kernel

theorem m2i1_pos {a : ℝ} (h1 : (1 : ℝ) ≤ a) (h2 : a ≤ (2 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((2 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 8) (H := 4) (pipeNums_of_ok m2i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m2i1_1 m2i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
