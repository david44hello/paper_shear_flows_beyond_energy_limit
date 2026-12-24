-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 4
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n12 : Form :=
  .cons 0 0 (cons 4760848 0 (cons 0 0 (cons 16247195 0 (cons 0 0 (cons 0 20613817 (cons 0 0 (cons 10419438 0 nil))))))) <|
  .cons 0 2 (cons 70868885 0 (cons 0 0 (cons 596329798 0 (cons 0 0 (cons 86113248 0 (cons 0 0 (cons 0 131338014 nil))))))) <|
  .cons 0 3 (cons 306168836 0 (cons 0 0 (cons 0 1810286201 (cons 0 0 (cons 2450265836 0 (cons 0 0 (cons 0 972221523 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 6569913 (cons 0 0 (cons 1619583 0 (cons 0 0 (cons 2833804 0 (cons 0 0 (cons 0 3433204 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 949479 0 (cons 0 0 (cons 0 5543010 (cons 0 0 (cons 6267599 0 (cons 0 0 (cons 0 1778477 nil)))))))) <|
  .cons 1 1 (cons 4760848 0 (cons 0 0 (cons 16247195 0 (cons 0 0 (cons 0 20613817 (cons 0 0 (cons 10419438 0 nil))))))) <|
  .cons 1 2 (cons 0 306168836 (cons 0 0 (cons 1810286201 0 (cons 0 0 (cons 0 2450265836 (cons 0 0 (cons 972221523 0 nil))))))) <|
  .cons 1 3 (cons 70868885 0 (cons 0 0 (cons 596329798 0 (cons 0 0 (cons 86113248 0 (cons 0 0 (cons 0 131338014 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 949479 (cons 0 0 (cons 5543010 0 (cons 0 0 (cons 0 6267599 (cons 0 0 (cons 1778477 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 6569913 (cons 0 0 (cons 1619583 0 (cons 0 0 (cons 2833804 0 (cons 0 0 (cons 0 3433204 nil)))))))) <|
  .cons 2 2 (cons 0 1845869512 (cons 0 0 (cons 14023801495 0 (cons 0 0 (cons 17921923334 0 (cons 0 0 (cons 0 10267877477 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 13389312 0 (cons 0 0 (cons 0 372533185 (cons 0 0 (cons 267105896 0 (cons 0 0 (cons 0 87123237 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 34334892 0 (cons 0 0 (cons 0 87488745 (cons 0 0 (cons 117940096 0 (cons 0 0 (cons 0 49235064 nil)))))))) <|
  .cons 3 3 (cons 0 1845869512 (cons 0 0 (cons 14023801495 0 (cons 0 0 (cons 17921923334 0 (cons 0 0 (cons 0 10267877477 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 34334892 (cons 0 0 (cons 87488745 0 (cons 0 0 (cons 0 117940096 (cons 0 0 (cons 49235064 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 13389312 0 (cons 0 0 (cons 0 372533185 (cons 0 0 (cons 267105896 0 (cons 0 0 (cons 0 87123237 nil)))))))) <|
  .cons 4 4 (cons 0 551873 (cons 0 0 (cons 3070744 0 (cons 0 0 (cons 0 2314480 (cons 0 0 (cons 1224934 0 nil))))))) <|
  .cons 5 5 (cons 0 551873 (cons 0 0 (cons 3070744 0 (cons 0 0 (cons 0 2314480 (cons 0 0 (cons 1224934 0 nil))))))) <|
  .nil

noncomputable def n12_t : Row := (cons 0 0 (cons 0 8536457216 nil))
noncomputable def n12_x : Row := nil
noncomputable def n12_p : Row := nil

theorem n12_n : numsOk 25 128 100 8141 (2 ^ 21) tB nil nil n12_t n12_x n12_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n12_1 : checkOne 25 128 114 (cst 12995 0) 512 14 [15, 12, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2] n12_t n12_x n12_p n12 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n12_2 : checkOne 25 128 116 (cst 13455 0) 512 14 [20, 12, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] n12_t n12_x n12_p n12 = true := by decide +kernel

theorem n12_pos {a : ℝ} (h1 : (57 / 64 : ℝ) ≤ a) (h2 : a ≤ (29 / 32 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 114) (H := 1) (pipeNums_of_ok n12_n (by norm_num) (by norm_num) (by norm_num)) n12_1 n12_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n13 : Form :=
  .cons 0 0 (cons 4744896 0 (cons 0 0 (cons 16059086 0 (cons 0 0 (cons 0 20621506 (cons 0 0 (cons 10468436 0 nil))))))) <|
  .cons 0 2 (cons 71810785 0 (cons 0 0 (cons 601102248 0 (cons 0 0 (cons 78872472 0 (cons 0 0 (cons 0 129282173 nil))))))) <|
  .cons 0 3 (cons 306981498 0 (cons 0 0 (cons 0 1812885070 (cons 0 0 (cons 2454035070 0 (cons 0 0 (cons 0 973830763 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 6528927 (cons 0 0 (cons 1639337 0 (cons 0 0 (cons 2961115 0 (cons 0 0 (cons 0 3541031 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 962296 0 (cons 0 0 (cons 0 5613638 (cons 0 0 (cons 6326959 0 (cons 0 0 (cons 0 1776177 nil)))))))) <|
  .cons 1 1 (cons 4744896 0 (cons 0 0 (cons 16059086 0 (cons 0 0 (cons 0 20621506 (cons 0 0 (cons 10468436 0 nil))))))) <|
  .cons 1 2 (cons 0 306981498 (cons 0 0 (cons 1812885070 0 (cons 0 0 (cons 0 2454035070 (cons 0 0 (cons 973830763 0 nil))))))) <|
  .cons 1 3 (cons 71810785 0 (cons 0 0 (cons 601102248 0 (cons 0 0 (cons 78872472 0 (cons 0 0 (cons 0 129282173 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 962296 (cons 0 0 (cons 5613638 0 (cons 0 0 (cons 0 6326959 (cons 0 0 (cons 1776177 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 6528927 (cons 0 0 (cons 1639337 0 (cons 0 0 (cons 2961115 0 (cons 0 0 (cons 0 3541031 nil)))))))) <|
  .cons 2 2 (cons 0 1811893318 (cons 0 0 (cons 14007975187 0 (cons 0 0 (cons 18330238026 0 (cons 0 0 (cons 0 10527271611 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 14282383 0 (cons 0 0 (cons 0 378819551 (cons 0 0 (cons 276714618 0 (cons 0 0 (cons 0 91793364 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 34543354 0 (cons 0 0 (cons 0 89943429 (cons 0 0 (cons 120867521 0 (cons 0 0 (cons 0 49780116 nil)))))))) <|
  .cons 3 3 (cons 0 1811893318 (cons 0 0 (cons 14007975187 0 (cons 0 0 (cons 18330238026 0 (cons 0 0 (cons 0 10527271611 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 34543354 (cons 0 0 (cons 89943429 0 (cons 0 0 (cons 0 120867521 (cons 0 0 (cons 49780116 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 14282383 0 (cons 0 0 (cons 0 378819551 (cons 0 0 (cons 276714618 0 (cons 0 0 (cons 0 91793364 nil)))))))) <|
  .cons 4 4 (cons 0 553122 (cons 0 0 (cons 3080720 0 (cons 0 0 (cons 0 2372845 (cons 0 0 (cons 1263539 0 nil))))))) <|
  .cons 5 5 (cons 0 553122 (cons 0 0 (cons 3080720 0 (cons 0 0 (cons 0 2372845 (cons 0 0 (cons 1263539 0 nil))))))) <|
  .nil

noncomputable def n13_t : Row := (cons 0 0 (cons 0 8536457216 nil))
noncomputable def n13_x : Row := nil
noncomputable def n13_p : Row := nil

theorem n13_n : numsOk 25 128 100 8141 (2 ^ 21) tB nil nil n13_t n13_x n13_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n13_1 : checkOne 25 128 116 (cst 13455 0) 512 14 [15, 12, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 1] n13_t n13_x n13_p n13 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n13_2 : checkOne 25 128 118 (cst 13923 0) 512 14 [20, 12, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] n13_t n13_x n13_p n13 = true := by decide +kernel

theorem n13_pos {a : ℝ} (h1 : (29 / 32 : ℝ) ≤ a) (h2 : a ≤ (59 / 64 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 116) (H := 1) (pipeNums_of_ok n13_n (by norm_num) (by norm_num) (by norm_num)) n13_1 n13_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n14 : Form :=
  .cons 0 0 (cons 4727904 0 (cons 0 0 (cons 15869079 0 (cons 0 0 (cons 0 20610348 (cons 0 0 (cons 10502613 0 nil))))))) <|
  .cons 0 2 (cons 72726171 0 (cons 0 0 (cons 605378024 0 (cons 0 0 (cons 72465817 0 (cons 0 0 (cons 0 127788415 nil))))))) <|
  .cons 0 3 (cons 307749640 0 (cons 0 0 (cons 0 1815506779 (cons 0 0 (cons 2457921009 0 (cons 0 0 (cons 0 975470263 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 6486232 (cons 0 0 (cons 1650623 0 (cons 0 0 (cons 3093682 0 (cons 0 0 (cons 0 3647853 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 976385 0 (cons 0 0 (cons 0 5687981 (cons 0 0 (cons 6390520 0 (cons 0 0 (cons 0 1775518 nil)))))))) <|
  .cons 1 1 (cons 4727904 0 (cons 0 0 (cons 15869079 0 (cons 0 0 (cons 0 20610348 (cons 0 0 (cons 10502613 0 nil))))))) <|
  .cons 1 2 (cons 0 307749640 (cons 0 0 (cons 1815506779 0 (cons 0 0 (cons 0 2457921009 (cons 0 0 (cons 975470263 0 nil))))))) <|
  .cons 1 3 (cons 72726171 0 (cons 0 0 (cons 605378024 0 (cons 0 0 (cons 72465817 0 (cons 0 0 (cons 0 127788415 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 976385 (cons 0 0 (cons 5687981 0 (cons 0 0 (cons 0 6390520 (cons 0 0 (cons 1775518 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 6486232 (cons 0 0 (cons 1650623 0 (cons 0 0 (cons 3093682 0 (cons 0 0 (cons 0 3647853 nil)))))))) <|
  .cons 2 2 (cons 0 1778342318 (cons 0 0 (cons 13988630971 0 (cons 0 0 (cons 18740920571 0 (cons 0 0 (cons 0 10788450444 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 15257173 0 (cons 0 0 (cons 0 385276589 (cons 0 0 (cons 286487616 0 (cons 0 0 (cons 0 96467862 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 34728582 0 (cons 0 0 (cons 0 92353519 (cons 0 0 (cons 123794413 0 (cons 0 0 (cons 0 50338265 nil)))))))) <|
  .cons 3 3 (cons 0 1778342318 (cons 0 0 (cons 13988630971 0 (cons 0 0 (cons 18740920571 0 (cons 0 0 (cons 0 10788450444 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 34728582 (cons 0 0 (cons 92353519 0 (cons 0 0 (cons 0 123794413 (cons 0 0 (cons 50338265 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 15257173 0 (cons 0 0 (cons 0 385276589 (cons 0 0 (cons 286487616 0 (cons 0 0 (cons 0 96467862 nil)))))))) <|
  .cons 4 4 (cons 0 554434 (cons 0 0 (cons 3091444 0 (cons 0 0 (cons 0 2432069 (cons 0 0 (cons 1302376 0 nil))))))) <|
  .cons 5 5 (cons 0 554434 (cons 0 0 (cons 3091444 0 (cons 0 0 (cons 0 2432069 (cons 0 0 (cons 1302376 0 nil))))))) <|
  .nil

noncomputable def n14_t : Row := (cons 0 0 (cons 0 8536457216 nil))
noncomputable def n14_x : Row := nil
noncomputable def n14_p : Row := nil

theorem n14_n : numsOk 25 128 100 8141 (2 ^ 21) tB nil nil n14_t n14_x n14_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n14_1 : checkOne 25 128 118 (cst 13923 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3] n14_t n14_x n14_p n14 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n14_2 : checkOne 25 128 120 (cst 14399 0) 512 14 [20, 12, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3] n14_t n14_x n14_p n14 = true := by decide +kernel

theorem n14_pos {a : ℝ} (h1 : (59 / 64 : ℝ) ≤ a) (h2 : a ≤ (15 / 16 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 118) (H := 1) (pipeNums_of_ok n14_n (by norm_num) (by norm_num) (by norm_num)) n14_1 n14_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
