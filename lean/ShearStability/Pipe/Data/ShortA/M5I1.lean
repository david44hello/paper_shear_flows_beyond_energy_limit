-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L126.Profile

/-!
# The angular number 5, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.ShortA

open ShearStability.Tube Row

noncomputable def m5i1 : Form :=
  .cons 0 0 (cons 0 1915657 (cons 0 0 (cons 4055278 0 (cons 0 0 (cons 0 206134 (cons 0 0 (cons 0 1808566 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 78060880 0 (cons 0 0 (cons 0 307005349 (cons 0 0 (cons 462665488 0 (cons 0 0 (cons 0 228851359 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 45650638 0 (cons 0 0 (cons 0 176346571 (cons 0 0 (cons 203184764 0 (cons 0 0 (cons 0 72450707 nil)))))))) <|
  .cons 0 4 (cons 0 5275501 (cons 0 0 (cons 16296241 0 (cons 0 0 (cons 0 22264675 (cons 0 0 (cons 10861804 0 nil))))))) <|
  .cons 0 5 (cons 161002 0 (cons 0 0 (cons 0 571494 (cons 0 0 (cons 0 70941 (cons 0 0 (cons 490940 0 nil))))))) <|
  .cons 1 1 (cons 0 1915657 (cons 0 0 (cons 4055278 0 (cons 0 0 (cons 0 206134 (cons 0 0 (cons 0 1808566 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 45650638 (cons 0 0 (cons 176346571 0 (cons 0 0 (cons 0 203184764 (cons 0 0 (cons 72450707 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 78060880 0 (cons 0 0 (cons 0 307005349 (cons 0 0 (cons 462665488 0 (cons 0 0 (cons 0 228851359 nil)))))))) <|
  .cons 1 4 (cons 0 161002 (cons 0 0 (cons 571494 0 (cons 0 0 (cons 70941 0 (cons 0 0 (cons 0 490940 nil))))))) <|
  .cons 1 5 (cons 0 5275501 (cons 0 0 (cons 16296241 0 (cons 0 0 (cons 0 22264675 (cons 0 0 (cons 10861804 0 nil))))))) <|
  .cons 2 2 (cons 0 15485598 (cons 0 0 (cons 0 410406456 (cons 0 0 (cons 1184779295 0 (cons 0 0 (cons 0 610117920 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 29228951 0 (cons 0 0 (cons 0 69806459 (cons 0 0 (cons 0 17215378 (cons 0 0 (cons 50283298 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 2967819 0 (cons 0 0 (cons 55361882 0 (cons 0 0 (cons 0 120198180 (cons 0 0 (cons 62185756 0 nil)))))))) <|
  .cons 3 3 (cons 0 15485598 (cons 0 0 (cons 0 410406456 (cons 0 0 (cons 1184779295 0 (cons 0 0 (cons 0 610117920 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 2967819 (cons 0 0 (cons 0 55361882 (cons 0 0 (cons 120198180 0 (cons 0 0 (cons 0 62185756 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 29228951 0 (cons 0 0 (cons 0 69806459 (cons 0 0 (cons 0 17215378 (cons 0 0 (cons 50283298 0 nil)))))))) <|
  .cons 4 4 (cons 0 2577540 (cons 0 0 (cons 2352855 0 (cons 0 0 (cons 3812167 0 (cons 0 0 (cons 0 1643069 nil))))))) <|
  .cons 5 5 (cons 0 2577540 (cons 0 0 (cons 2352855 0 (cons 0 0 (cons 3812167 0 (cons 0 0 (cons 0 1643069 nil))))))) <|
  .nil

noncomputable def m5i1_t : Row := (cons 0 0 (cons 0 1422556992 (cons 0 0 (cons 0 1098108288 (cons 0 0 (cons 710188992 0 nil))))))
noncomputable def m5i1_x : Row := (cons 70789824 0 nil)
noncomputable def m5i1_p : Row := (cons 1106091 0 nil)

theorem m5i1_n : numsOk 20480 8 10 873 (2 ^ 24) L126.F.tA L126.F.xA L126.F.xA m5i1_t m5i1_x m5i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m5i1_1 : checkHigh 20480 8 5 32 (cst 448 0) 256 14 [60, 50, 31, 25, 15, 12, 13, 10, 11, 12, 9, 6, 2] m5i1_t m5i1_x m5i1_p m5i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m5i1_2 : checkHigh 20480 8 5 80 (cst 5824 0) 256 14 [60, 50, 42, 26, 21, 12, 13, 10, 8, 7, 5, 2] m5i1_t m5i1_x m5i1_p m5i1 = true := by decide +kernel

theorem m5i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (873 : ℕ) : ℝ) (rf L126.F.tA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) (rf L126.F.xA (2 ^ 24)) a ((5 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m5i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m5i1_1 m5i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.ShortA
