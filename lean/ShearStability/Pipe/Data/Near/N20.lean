-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 20
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n60 : Form :=
  .cons 0 0 (cons 180094 0 (cons 0 0 (cons 866227 0 (cons 0 0 (cons 0 1216462 (cons 0 0 (cons 390617 0 nil))))))) <|
  .cons 0 2 (cons 1174381 0 (cons 0 0 (cons 8319924 0 (cons 0 0 (cons 10277125 0 (cons 0 0 (cons 0 14754642 nil))))))) <|
  .cons 0 3 (cons 4175456 0 (cons 0 0 (cons 0 26202246 (cons 0 0 (cons 39116396 0 (cons 0 0 (cons 0 17350043 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 246106 (cons 0 0 (cons 0 375880 (cons 0 0 (cons 1277293 0 (cons 0 0 (cons 0 781942 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 126089 0 (cons 0 0 (cons 0 613175 (cons 0 0 (cons 681985 0 (cons 0 0 (cons 0 190790 nil)))))))) <|
  .cons 1 1 (cons 180094 0 (cons 0 0 (cons 866227 0 (cons 0 0 (cons 0 1216462 (cons 0 0 (cons 390617 0 nil))))))) <|
  .cons 1 2 (cons 0 4175456 (cons 0 0 (cons 26202246 0 (cons 0 0 (cons 0 39116396 (cons 0 0 (cons 17350043 0 nil))))))) <|
  .cons 1 3 (cons 1174381 0 (cons 0 0 (cons 8319924 0 (cons 0 0 (cons 10277125 0 (cons 0 0 (cons 0 14754642 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 126089 (cons 0 0 (cons 613175 0 (cons 0 0 (cons 0 681985 (cons 0 0 (cons 190790 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 246106 (cons 0 0 (cons 0 375880 (cons 0 0 (cons 1277293 0 (cons 0 0 (cons 0 781942 nil)))))))) <|
  .cons 2 2 (cons 0 6320024 (cons 0 0 (cons 45346656 0 (cons 0 0 (cons 210251710 0 (cons 0 0 (cons 0 176613886 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 1693885 0 (cons 0 0 (cons 0 13919997 (cons 0 0 (cons 17719367 0 (cons 0 0 (cons 0 7357888 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 496612 0 (cons 0 0 (cons 0 3449384 (cons 0 0 (cons 6321592 0 (cons 0 0 (cons 0 2992946 nil)))))))) <|
  .cons 3 3 (cons 0 6320024 (cons 0 0 (cons 45346656 0 (cons 0 0 (cons 210251710 0 (cons 0 0 (cons 0 176613886 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 496612 (cons 0 0 (cons 3449384 0 (cons 0 0 (cons 0 6321592 (cons 0 0 (cons 2992946 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 1693885 0 (cons 0 0 (cons 0 13919997 (cons 0 0 (cons 17719367 0 (cons 0 0 (cons 0 7357888 nil)))))))) <|
  .cons 4 4 (cons 0 43160 (cons 0 0 (cons 302949 0 (cons 0 0 (cons 0 460721 (cons 0 0 (cons 259717 0 nil))))))) <|
  .cons 5 5 (cons 0 43160 (cons 0 0 (cons 302949 0 (cons 0 0 (cons 0 460721 (cons 0 0 (cons 259717 0 nil))))))) <|
  .nil

noncomputable def n60_t : Row := (cons 0 0 (cons 0 133382144 nil))
noncomputable def n60_x : Row := nil
noncomputable def n60_p : Row := nil

theorem n60_n : numsOk 25 32 100 8141 (2 ^ 21) tB nil nil n60_t n60_x n60_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n60_1 : checkOne 25 32 48 (cst 2303 0) 512 14 [20, 16, 13, 14, 15, 12, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 3] n60_t n60_x n60_p n60 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n60_2 : checkOne 25 32 50 (cst 2499 0) 512 14 [37, 22, 24, 20, 22, 24, 20, 16, 18, 20, 16, 18, 15, 16, 18, 15, 12, 13, 10, 11, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 5] n60_t n60_x n60_p n60 = true := by decide +kernel

theorem n60_pos {a : ℝ} (h1 : (3 / 2 : ℝ) ≤ a) (h2 : a ≤ (25 / 16 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 48) (H := 1) (pipeNums_of_ok n60_n (by norm_num) (by norm_num) (by norm_num)) n60_1 n60_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n61 : Form :=
  .cons 0 0 (cons 170177 0 (cons 0 0 (cons 798674 0 (cons 0 0 (cons 0 1069098 (cons 0 0 (cons 307097 0 nil))))))) <|
  .cons 0 2 (cons 1160210 0 (cons 0 0 (cons 8227699 0 (cons 0 0 (cons 10123425 0 (cons 0 0 (cons 0 14583294 nil))))))) <|
  .cons 0 3 (cons 4143387 0 (cons 0 0 (cons 0 26210914 (cons 0 0 (cons 39138029 0 (cons 0 0 (cons 0 17307316 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 217417 (cons 0 0 (cons 0 417862 (cons 0 0 (cons 1263502 0 (cons 0 0 (cons 0 747093 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 112166 0 (cons 0 0 (cons 0 582771 (cons 0 0 (cons 680370 0 (cons 0 0 (cons 0 206023 nil)))))))) <|
  .cons 1 1 (cons 170177 0 (cons 0 0 (cons 798674 0 (cons 0 0 (cons 0 1069098 (cons 0 0 (cons 307097 0 nil))))))) <|
  .cons 1 2 (cons 0 4143387 (cons 0 0 (cons 26210914 0 (cons 0 0 (cons 0 39138029 (cons 0 0 (cons 17307316 0 nil))))))) <|
  .cons 1 3 (cons 1160210 0 (cons 0 0 (cons 8227699 0 (cons 0 0 (cons 10123425 0 (cons 0 0 (cons 0 14583294 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 112166 (cons 0 0 (cons 582771 0 (cons 0 0 (cons 0 680370 (cons 0 0 (cons 206023 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 217417 (cons 0 0 (cons 0 417862 (cons 0 0 (cons 1263502 0 (cons 0 0 (cons 0 747093 nil)))))))) <|
  .cons 2 2 (cons 0 6127856 (cons 0 0 (cons 47208549 0 (cons 0 0 (cons 205985761 0 (cons 0 0 (cons 0 173467467 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 1715583 0 (cons 0 0 (cons 0 13913690 (cons 0 0 (cons 17603157 0 (cons 0 0 (cons 0 7244263 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 289159 0 (cons 0 0 (cons 0 2955645 (cons 0 0 (cons 6063912 0 (cons 0 0 (cons 0 3023042 nil)))))))) <|
  .cons 3 3 (cons 0 6127856 (cons 0 0 (cons 47208549 0 (cons 0 0 (cons 205985761 0 (cons 0 0 (cons 0 173467467 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 289159 (cons 0 0 (cons 2955645 0 (cons 0 0 (cons 0 6063912 (cons 0 0 (cons 3023042 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 1715583 0 (cons 0 0 (cons 0 13913690 (cons 0 0 (cons 17603157 0 (cons 0 0 (cons 0 7244263 nil)))))))) <|
  .cons 4 4 (cons 0 43468 (cons 0 0 (cons 298413 0 (cons 0 0 (cons 0 447891 (cons 0 0 (cons 250288 0 nil))))))) <|
  .cons 5 5 (cons 0 43468 (cons 0 0 (cons 298413 0 (cons 0 0 (cons 0 447891 (cons 0 0 (cons 250288 0 nil))))))) <|
  .nil

noncomputable def n61_t : Row := (cons 0 0 (cons 0 133382144 nil))
noncomputable def n61_x : Row := nil
noncomputable def n61_p : Row := nil

theorem n61_n : numsOk 25 32 100 8141 (2 ^ 21) tB nil nil n61_t n61_x n61_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n61_1 : checkOne 25 32 50 (cst 2499 0) 512 14 [27, 22, 18, 15, 16, 13, 14, 15, 12, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 13, 10, 11, 12, 9, 9, 13, 10, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 7, 3] n61_t n61_x n61_p n61 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n61_2 : checkOne 25 32 52 (cst 2703 0) 512 14 [37, 30, 24, 27, 22, 24, 20, 22, 18, 20, 16, 18, 20, 16, 13, 14, 11, 12, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 2] n61_t n61_x n61_p n61 = true := by decide +kernel

theorem n61_pos {a : ℝ} (h1 : (25 / 16 : ℝ) ≤ a) (h2 : a ≤ (13 / 8 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 50) (H := 1) (pipeNums_of_ok n61_n (by norm_num) (by norm_num) (by norm_num)) n61_1 n61_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n62 : Form :=
  .cons 0 0 (cons 42921 0 (cons 0 0 (cons 137825 0 (cons 0 0 (cons 0 125787 (cons 0 0 (cons 0 28624 nil))))))) <|
  .cons 0 2 (cons 152982 0 (cons 0 0 (cons 457324 0 (cons 0 0 (cons 3034959 0 (cons 0 0 (cons 0 3335232 nil))))))) <|
  .cons 0 3 (cons 546400 0 (cons 0 0 (cons 0 3703931 (cons 0 0 (cons 5935911 0 (cons 0 0 (cons 0 2812484 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 33041 (cons 0 0 (cons 0 187420 (cons 0 0 (cons 447498 0 (cons 0 0 (cons 0 244594 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 45589 0 (cons 0 0 (cons 0 233971 (cons 0 0 (cons 303713 0 (cons 0 0 (cons 0 114478 nil)))))))) <|
  .cons 1 1 (cons 42921 0 (cons 0 0 (cons 137825 0 (cons 0 0 (cons 0 125787 (cons 0 0 (cons 0 28624 nil))))))) <|
  .cons 1 2 (cons 0 546400 (cons 0 0 (cons 3703931 0 (cons 0 0 (cons 0 5935911 (cons 0 0 (cons 2812484 0 nil))))))) <|
  .cons 1 3 (cons 152982 0 (cons 0 0 (cons 457324 0 (cons 0 0 (cons 3034959 0 (cons 0 0 (cons 0 3335232 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 45589 (cons 0 0 (cons 233971 0 (cons 0 0 (cons 0 303713 (cons 0 0 (cons 114478 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 33041 (cons 0 0 (cons 0 187420 (cons 0 0 (cons 447498 0 (cons 0 0 (cons 0 244594 nil)))))))) <|
  .cons 2 2 (cons 0 285281 (cons 0 0 (cons 1264198 0 (cons 0 0 (cons 19106272 0 (cons 0 0 (cons 0 16375188 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 339751 0 (cons 0 0 (cons 0 2310567 (cons 0 0 (cons 3032352 0 (cons 0 0 (cons 0 1219630 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 6100 (cons 0 0 (cons 0 527129 (cons 0 0 (cons 1377460 0 (cons 0 0 (cons 0 800247 nil)))))))) <|
  .cons 3 3 (cons 0 285281 (cons 0 0 (cons 1264198 0 (cons 0 0 (cons 19106272 0 (cons 0 0 (cons 0 16375188 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 6100 0 (cons 0 0 (cons 527129 0 (cons 0 0 (cons 0 1377460 (cons 0 0 (cons 800247 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 339751 0 (cons 0 0 (cons 0 2310567 (cons 0 0 (cons 3032352 0 (cons 0 0 (cons 0 1219630 nil)))))))) <|
  .cons 4 4 (cons 0 11655 (cons 0 0 (cons 88009 0 (cons 0 0 (cons 0 147708 (cons 0 0 (cons 84151 0 nil))))))) <|
  .cons 5 5 (cons 0 11655 (cons 0 0 (cons 88009 0 (cons 0 0 (cons 0 147708 (cons 0 0 (cons 84151 0 nil))))))) <|
  .nil

noncomputable def n62_t : Row := (cons 0 0 (cons 0 16672768 nil))
noncomputable def n62_x : Row := nil
noncomputable def n62_p : Row := nil

theorem n62_n : numsOk 25 16 100 8141 (2 ^ 21) tB nil nil n62_t n62_x n62_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n62_1 : checkOne 25 16 26 (cst 675 0) 512 14 [27, 16, 18, 15, 16, 13, 14, 15, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 13, 14, 15, 16, 13, 14, 15, 16, 13, 10, 11, 9, 6, 4, 5, 2] n62_t n62_x n62_p n62 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n62_2 : checkOne 25 16 28 (cst 783 0) 512 14 [50, 31, 34, 28, 31, 25, 27, 22, 24, 20, 22, 18, 15, 16, 13, 10, 8, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 3, 2] n62_t n62_x n62_p n62 = true := by decide +kernel

theorem n62_pos {a : ℝ} (h1 : (13 / 8 : ℝ) ≤ a) (h2 : a ≤ (7 / 4 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 26) (H := 1) (pipeNums_of_ok n62_n (by norm_num) (by norm_num) (by norm_num)) n62_1 n62_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
