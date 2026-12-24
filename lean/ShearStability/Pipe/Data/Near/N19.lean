-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 19
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n57 : Form :=
  .cons 0 0 (cons 854863 0 (cons 0 0 (cons 3493717 0 (cons 0 0 (cons 0 5193695 (cons 0 0 (cons 2233784 0 nil))))))) <|
  .cons 0 2 (cons 9874635 0 (cons 0 0 (cons 77496805 0 (cons 0 0 (cons 29008756 0 (cons 0 0 (cons 0 56967190 nil))))))) <|
  .cons 0 3 (cons 35498270 0 (cons 0 0 (cons 0 215588963 (cons 0 0 (cons 307213213 0 (cons 0 0 (cons 0 129068719 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1220891 (cons 0 0 (cons 0 459487 (cons 0 0 (cons 3086454 0 (cons 0 0 (cons 0 2151623 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 408216 0 (cons 0 0 (cons 0 2046206 (cons 0 0 (cons 2196859 0 (cons 0 0 (cons 0 550530 nil)))))))) <|
  .cons 1 1 (cons 854863 0 (cons 0 0 (cons 3493717 0 (cons 0 0 (cons 0 5193695 (cons 0 0 (cons 2233784 0 nil))))))) <|
  .cons 1 2 (cons 0 35498270 (cons 0 0 (cons 215588963 0 (cons 0 0 (cons 0 307213213 (cons 0 0 (cons 129068719 0 nil))))))) <|
  .cons 1 3 (cons 9874635 0 (cons 0 0 (cons 77496805 0 (cons 0 0 (cons 29008756 0 (cons 0 0 (cons 0 56967190 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 408216 (cons 0 0 (cons 2046206 0 (cons 0 0 (cons 0 2196859 (cons 0 0 (cons 550530 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1220891 (cons 0 0 (cons 0 459487 (cons 0 0 (cons 3086454 0 (cons 0 0 (cons 0 2151623 nil)))))))) <|
  .cons 2 2 (cons 0 94675681 (cons 0 0 (cons 825261580 0 (cons 0 0 (cons 2342834968 0 (cons 0 0 (cons 0 1732583464 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 8860835 0 (cons 0 0 (cons 0 84883462 (cons 0 0 (cons 95366854 0 (cons 0 0 (cons 0 38391277 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 4779802 0 (cons 0 0 (cons 0 21294099 (cons 0 0 (cons 32862607 0 (cons 0 0 (cons 0 13602101 nil)))))))) <|
  .cons 3 3 (cons 0 94675681 (cons 0 0 (cons 825261580 0 (cons 0 0 (cons 2342834968 0 (cons 0 0 (cons 0 1732583464 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 4779802 (cons 0 0 (cons 21294099 0 (cons 0 0 (cons 0 32862607 (cons 0 0 (cons 13602101 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 8860835 0 (cons 0 0 (cons 0 84883462 (cons 0 0 (cons 95366854 0 (cons 0 0 (cons 0 38391277 nil)))))))) <|
  .cons 4 4 (cons 0 157216 (cons 0 0 (cons 1002222 0 (cons 0 0 (cons 0 1322584 (cons 0 0 (cons 745837 0 nil))))))) <|
  .cons 5 5 (cons 0 157216 (cons 0 0 (cons 1002222 0 (cons 0 0 (cons 0 1322584 (cons 0 0 (cons 745837 0 nil))))))) <|
  .nil

noncomputable def n57_t : Row := (cons 0 0 (cons 0 1067057152 nil))
noncomputable def n57_x : Row := nil
noncomputable def n57_p : Row := nil

theorem n57_n : numsOk 25 64 100 8141 (2 ^ 21) tB nil nil n57_t n57_x n57_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n57_1 : checkOne 25 64 88 (cst 7743 0) 512 14 [20, 12, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4] n57_t n57_x n57_p n57 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n57_2 : checkOne 25 64 90 (cst 8099 0) 512 14 [27, 22, 18, 15, 16, 13, 14, 15, 16, 13, 14, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] n57_t n57_x n57_p n57 = true := by decide +kernel

theorem n57_pos {a : ℝ} (h1 : (11 / 8 : ℝ) ≤ a) (h2 : a ≤ (45 / 32 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 88) (H := 1) (pipeNums_of_ok n57_n (by norm_num) (by norm_num) (by norm_num)) n57_1 n57_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n58 : Form :=
  .cons 0 0 (cons 824100 0 (cons 0 0 (cons 3414920 0 (cons 0 0 (cons 0 4953733 (cons 0 0 (cons 2056190 0 nil))))))) <|
  .cons 0 2 (cons 9762629 0 (cons 0 0 (cons 77857554 0 (cons 0 0 (cons 28715495 0 (cons 0 0 (cons 0 57527750 nil))))))) <|
  .cons 0 3 (cons 35008499 0 (cons 0 0 (cons 0 213838594 (cons 0 0 (cons 305606209 0 (cons 0 0 (cons 0 128605493 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1165077 (cons 0 0 (cons 0 566862 (cons 0 0 (cons 3117063 0 (cons 0 0 (cons 0 2104894 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 380298 0 (cons 0 0 (cons 0 1971376 (cons 0 0 (cons 2171679 0 (cons 0 0 (cons 0 572834 nil)))))))) <|
  .cons 1 1 (cons 824100 0 (cons 0 0 (cons 3414920 0 (cons 0 0 (cons 0 4953733 (cons 0 0 (cons 2056190 0 nil))))))) <|
  .cons 1 2 (cons 0 35008499 (cons 0 0 (cons 213838594 0 (cons 0 0 (cons 0 305606209 (cons 0 0 (cons 128605493 0 nil))))))) <|
  .cons 1 3 (cons 9762629 0 (cons 0 0 (cons 77857554 0 (cons 0 0 (cons 28715495 0 (cons 0 0 (cons 0 57527750 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 380298 (cons 0 0 (cons 1971376 0 (cons 0 0 (cons 0 2171679 (cons 0 0 (cons 572834 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1165077 (cons 0 0 (cons 0 566862 (cons 0 0 (cons 3117063 0 (cons 0 0 (cons 0 2104894 nil)))))))) <|
  .cons 2 2 (cons 0 96292763 (cons 0 0 (cons 853615515 0 (cons 0 0 (cons 2312087177 0 (cons 0 0 (cons 0 1718230816 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 8898510 0 (cons 0 0 (cons 0 84958627 (cons 0 0 (cons 95193787 0 (cons 0 0 (cons 0 38019795 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 4081927 0 (cons 0 0 (cons 0 19392697 (cons 0 0 (cons 31767396 0 (cons 0 0 (cons 0 13706272 nil)))))))) <|
  .cons 3 3 (cons 0 96292763 (cons 0 0 (cons 853615515 0 (cons 0 0 (cons 2312087177 0 (cons 0 0 (cons 0 1718230816 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 4081927 (cons 0 0 (cons 19392697 0 (cons 0 0 (cons 0 31767396 (cons 0 0 (cons 13706272 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 8898510 0 (cons 0 0 (cons 0 84958627 (cons 0 0 (cons 95193787 0 (cons 0 0 (cons 0 38019795 nil)))))))) <|
  .cons 4 4 (cons 0 158101 (cons 0 0 (cons 998206 0 (cons 0 0 (cons 0 1306779 (cons 0 0 (cons 730756 0 nil))))))) <|
  .cons 5 5 (cons 0 158101 (cons 0 0 (cons 998206 0 (cons 0 0 (cons 0 1306779 (cons 0 0 (cons 730756 0 nil))))))) <|
  .nil

noncomputable def n58_t : Row := (cons 0 0 (cons 0 1067057152 nil))
noncomputable def n58_x : Row := nil
noncomputable def n58_p : Row := nil

theorem n58_n : numsOk 25 64 100 8141 (2 ^ 21) tB nil nil n58_t n58_x n58_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n58_1 : checkOne 25 64 90 (cst 8099 0) 512 14 [20, 16, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 5] n58_t n58_x n58_p n58 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n58_2 : checkOne 25 64 92 (cst 8463 0) 512 14 [27, 22, 18, 15, 16, 18, 15, 16, 13, 14, 15, 12, 13, 14, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4] n58_t n58_x n58_p n58 = true := by decide +kernel

theorem n58_pos {a : ℝ} (h1 : (45 / 32 : ℝ) ≤ a) (h2 : a ≤ (23 / 16 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 90) (H := 1) (pipeNums_of_ok n58_n (by norm_num) (by norm_num) (by norm_num)) n58_1 n58_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n59 : Form :=
  .cons 0 0 (cons 190735 0 (cons 0 0 (cons 928516 0 (cons 0 0 (cons 0 1359504 (cons 0 0 (cons 475959 0 nil))))))) <|
  .cons 0 2 (cons 1188841 0 (cons 0 0 (cons 8283937 0 (cons 0 0 (cons 10523056 0 (cons 0 0 (cons 0 14876722 nil))))))) <|
  .cons 0 3 (cons 4220506 0 (cons 0 0 (cons 0 26374938 (cons 0 0 (cons 39458610 0 (cons 0 0 (cons 0 17594101 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 276050 (cons 0 0 (cons 0 322435 (cons 0 0 (cons 1271258 0 (cons 0 0 (cons 0 808009 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 142208 0 (cons 0 0 (cons 0 654536 (cons 0 0 (cons 700961 0 (cons 0 0 (cons 0 184316 nil)))))))) <|
  .cons 1 1 (cons 190735 0 (cons 0 0 (cons 928516 0 (cons 0 0 (cons 0 1359504 (cons 0 0 (cons 475959 0 nil))))))) <|
  .cons 1 2 (cons 0 4220506 (cons 0 0 (cons 26374938 0 (cons 0 0 (cons 0 39458610 (cons 0 0 (cons 17594101 0 nil))))))) <|
  .cons 1 3 (cons 1188841 0 (cons 0 0 (cons 8283937 0 (cons 0 0 (cons 10523056 0 (cons 0 0 (cons 0 14876722 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 142208 (cons 0 0 (cons 654536 0 (cons 0 0 (cons 0 700961 (cons 0 0 (cons 184316 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 276050 (cons 0 0 (cons 0 322435 (cons 0 0 (cons 1271258 0 (cons 0 0 (cons 0 808009 nil)))))))) <|
  .cons 2 2 (cons 0 6451335 (cons 0 0 (cons 42545712 0 (cons 0 0 (cons 214123333 0 (cons 0 0 (cons 0 178400239 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 1679073 0 (cons 0 0 (cons 0 13854159 (cons 0 0 (cons 17648305 0 (cons 0 0 (cons 0 7362803 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 696203 0 (cons 0 0 (cons 0 3932916 (cons 0 0 (cons 6636700 0 (cons 0 0 (cons 0 3028679 nil)))))))) <|
  .cons 3 3 (cons 0 6451335 (cons 0 0 (cons 42545712 0 (cons 0 0 (cons 214123333 0 (cons 0 0 (cons 0 178400239 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 696203 (cons 0 0 (cons 3932916 0 (cons 0 0 (cons 0 6636700 (cons 0 0 (cons 3028679 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 1679073 0 (cons 0 0 (cons 0 13854159 (cons 0 0 (cons 17648305 0 (cons 0 0 (cons 0 7362803 nil)))))))) <|
  .cons 4 4 (cons 0 42561 (cons 0 0 (cons 304767 0 (cons 0 0 (cons 0 469045 (cons 0 0 (cons 267226 0 nil))))))) <|
  .cons 5 5 (cons 0 42561 (cons 0 0 (cons 304767 0 (cons 0 0 (cons 0 469045 (cons 0 0 (cons 267226 0 nil))))))) <|
  .nil

noncomputable def n59_t : Row := (cons 0 0 (cons 0 133382144 nil))
noncomputable def n59_x : Row := nil
noncomputable def n59_p : Row := nil

theorem n59_n : numsOk 25 32 100 8141 (2 ^ 21) tB nil nil n59_t n59_x n59_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n59_1 : checkOne 25 32 46 (cst 2115 0) 512 14 [15, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 4, 3, 1] n59_t n59_x n59_p n59 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n59_2 : checkOne 25 32 48 (cst 2303 0) 512 14 [37, 22, 24, 20, 22, 24, 20, 16, 18, 15, 16, 18, 15, 16, 13, 14, 15, 12, 9, 9, 9, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] n59_t n59_x n59_p n59 = true := by decide +kernel

theorem n59_pos {a : ℝ} (h1 : (23 / 16 : ℝ) ≤ a) (h2 : a ≤ (3 / 2 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 46) (H := 1) (pipeNums_of_ok n59_n (by norm_num) (by norm_num) (by norm_num)) n59_1 n59_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
