-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n9 : Form :=
  .cons 0 0 (cons 1176548 0 (cons 0 0 (cons 4596078 0 (cons 0 0 (cons 0 6235444 (cons 0 0 (cons 2882494 0 nil))))))) <|
  .cons 0 2 (cons 8172846 0 (cons 0 0 (cons 63027300 0 (cons 0 0 (cons 35044873 0 (cons 0 0 (cons 0 42555447 nil))))))) <|
  .cons 0 3 (cons 36929705 0 (cons 0 0 (cons 0 228131636 (cons 0 0 (cons 324589232 0 (cons 0 0 (cons 0 137384726 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1810634 (cons 0 0 (cons 841106 0 (cons 0 0 (cons 699417 0 (cons 0 0 (cons 0 985268 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 383687 0 (cons 0 0 (cons 0 1802201 (cons 0 0 (cons 1989455 0 (cons 0 0 (cons 0 593420 nil)))))))) <|
  .cons 1 1 (cons 1176548 0 (cons 0 0 (cons 4596078 0 (cons 0 0 (cons 0 6235444 (cons 0 0 (cons 2882494 0 nil))))))) <|
  .cons 1 2 (cons 0 36929705 (cons 0 0 (cons 228131636 0 (cons 0 0 (cons 0 324589232 (cons 0 0 (cons 137384726 0 nil))))))) <|
  .cons 1 3 (cons 8172846 0 (cons 0 0 (cons 63027300 0 (cons 0 0 (cons 35044873 0 (cons 0 0 (cons 0 42555447 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 383687 (cons 0 0 (cons 1802201 0 (cons 0 0 (cons 0 1989455 (cons 0 0 (cons 593420 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1810634 (cons 0 0 (cons 841106 0 (cons 0 0 (cons 699417 0 (cons 0 0 (cons 0 985268 nil)))))))) <|
  .cons 2 2 (cons 0 131285763 (cons 0 0 (cons 753979581 0 (cons 0 0 (cons 1383933892 0 (cons 0 0 (cons 0 911501959 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 2973928 0 (cons 0 0 (cons 0 47115320 (cons 0 0 (cons 35648775 0 (cons 0 0 (cons 0 10383220 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 5742259 0 (cons 0 0 (cons 0 14349081 (cons 0 0 (cons 21081414 0 (cons 0 0 (cons 0 10597815 nil)))))))) <|
  .cons 3 3 (cons 0 131285763 (cons 0 0 (cons 753979581 0 (cons 0 0 (cons 1383933892 0 (cons 0 0 (cons 0 911501959 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 5742259 (cons 0 0 (cons 14349081 0 (cons 0 0 (cons 0 21081414 (cons 0 0 (cons 10597815 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 2973928 0 (cons 0 0 (cons 0 47115320 (cons 0 0 (cons 35648775 0 (cons 0 0 (cons 0 10383220 nil)))))))) <|
  .cons 4 4 (cons 0 130341 (cons 0 0 (cons 745919 0 (cons 0 0 (cons 0 625390 (cons 0 0 (cons 352864 0 nil))))))) <|
  .cons 5 5 (cons 0 130341 (cons 0 0 (cons 745919 0 (cons 0 0 (cons 0 625390 (cons 0 0 (cons 352864 0 nil))))))) <|
  .nil

noncomputable def n9_t : Row := (cons 0 0 (cons 0 1067057152 nil))
noncomputable def n9_x : Row := nil
noncomputable def n9_p : Row := nil

theorem n9_n : numsOk 25 64 100 8141 (2 ^ 21) tB nil nil n9_t n9_x n9_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n9_1 : checkOne 25 64 52 (cst 2703 0) 512 14 [20, 12, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 3, 3] n9_t n9_x n9_p n9 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n9_2 : checkOne 25 64 54 (cst 2915 0) 512 14 [27, 16, 13, 14, 15, 12, 13, 14, 11, 12, 13, 14, 11, 12, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] n9_t n9_x n9_p n9 = true := by decide +kernel

theorem n9_pos {a : ℝ} (h1 : (13 / 16 : ℝ) ≤ a) (h2 : a ≤ (27 / 32 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 52) (H := 1) (pipeNums_of_ok n9_n (by norm_num) (by norm_num) (by norm_num)) n9_1 n9_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n10 : Form :=
  .cons 0 0 (cons 1167165 0 (cons 0 0 (cons 4619146 0 (cons 0 0 (cons 0 6560148 (cons 0 0 (cons 3135885 0 nil))))))) <|
  .cons 0 2 (cons 8406485 0 (cons 0 0 (cons 65509631 0 (cons 0 0 (cons 30399205 0 (cons 0 0 (cons 0 40034927 nil))))))) <|
  .cons 0 3 (cons 37072919 0 (cons 0 0 (cons 0 227338143 (cons 0 0 (cons 322993839 0 (cons 0 0 (cons 0 136691254 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1815888 (cons 0 0 (cons 901024 0 (cons 0 0 (cons 795935 0 (cons 0 0 (cons 0 1109332 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 396570 0 (cons 0 0 (cons 0 1842925 (cons 0 0 (cons 1992771 0 (cons 0 0 (cons 0 567074 nil)))))))) <|
  .cons 1 1 (cons 1167165 0 (cons 0 0 (cons 4619146 0 (cons 0 0 (cons 0 6560148 (cons 0 0 (cons 3135885 0 nil))))))) <|
  .cons 1 2 (cons 0 37072919 (cons 0 0 (cons 227338143 0 (cons 0 0 (cons 0 322993839 (cons 0 0 (cons 136691254 0 nil))))))) <|
  .cons 1 3 (cons 8406485 0 (cons 0 0 (cons 65509631 0 (cons 0 0 (cons 30399205 0 (cons 0 0 (cons 0 40034927 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 396570 (cons 0 0 (cons 1842925 0 (cons 0 0 (cons 0 1992771 (cons 0 0 (cons 567074 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1815888 (cons 0 0 (cons 901024 0 (cons 0 0 (cons 795935 0 (cons 0 0 (cons 0 1109332 nil)))))))) <|
  .cons 2 2 (cons 0 127652522 (cons 0 0 (cons 749401956 0 (cons 0 0 (cons 1463630972 0 (cons 0 0 (cons 0 970590394 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 3171324 0 (cons 0 0 (cons 0 48990532 (cons 0 0 (cons 39218135 0 (cons 0 0 (cons 0 12535557 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 6210355 0 (cons 0 0 (cons 0 16194318 (cons 0 0 (cons 22724514 0 (cons 0 0 (cons 0 10836209 nil)))))))) <|
  .cons 3 3 (cons 0 127652522 (cons 0 0 (cons 749401956 0 (cons 0 0 (cons 1463630972 0 (cons 0 0 (cons 0 970590394 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 6210355 (cons 0 0 (cons 16194318 0 (cons 0 0 (cons 0 22724514 (cons 0 0 (cons 10836209 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 3171324 0 (cons 0 0 (cons 0 48990532 (cons 0 0 (cons 39218135 0 (cons 0 0 (cons 0 12535557 nil)))))))) <|
  .cons 4 4 (cons 0 130955 (cons 0 0 (cons 758430 0 (cons 0 0 (cons 0 678069 (cons 0 0 (cons 389837 0 nil))))))) <|
  .cons 5 5 (cons 0 130955 (cons 0 0 (cons 758430 0 (cons 0 0 (cons 0 678069 (cons 0 0 (cons 389837 0 nil))))))) <|
  .nil

noncomputable def n10_t : Row := (cons 0 0 (cons 0 1067057152 nil))
noncomputable def n10_x : Row := nil
noncomputable def n10_p : Row := nil

theorem n10_n : numsOk 25 64 100 8141 (2 ^ 21) tB nil nil n10_t n10_x n10_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n10_1 : checkOne 25 64 54 (cst 2915 0) 512 14 [15, 12, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 3, 3, 2, 1] n10_t n10_x n10_p n10 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n10_2 : checkOne 25 64 56 (cst 3135 0) 512 14 [27, 16, 13, 14, 11, 12, 13, 14, 11, 12, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n10_t n10_x n10_p n10 = true := by decide +kernel

theorem n10_pos {a : ℝ} (h1 : (27 / 32 : ℝ) ≤ a) (h2 : a ≤ (7 / 8 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 54) (H := 1) (pipeNums_of_ok n10_n (by norm_num) (by norm_num) (by norm_num)) n10_1 n10_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n11 : Form :=
  .cons 0 0 (cons 4775904 0 (cons 0 0 (cons 16433115 0 (cons 0 0 (cons 0 20588508 (cons 0 0 (cons 10356982 0 nil))))))) <|
  .cons 0 2 (cons 69903131 0 (cons 0 0 (cons 591058908 0 (cons 0 0 (cons 94128565 0 (cons 0 0 (cons 0 133905104 nil))))))) <|
  .cons 0 3 (cons 305321039 0 (cons 0 0 (cons 0 1807737257 (cons 0 0 (cons 2446600558 0 (cons 0 0 (cons 0 970610528 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 6609358 (cons 0 0 (cons 1592053 0 (cons 0 0 (cons 2711613 0 (cons 0 0 (cons 0 3324766 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 938047 0 (cons 0 0 (cons 0 5476337 (cons 0 0 (cons 6212161 0 (cons 0 0 (cons 0 1781988 nil)))))))) <|
  .cons 1 1 (cons 4775904 0 (cons 0 0 (cons 16433115 0 (cons 0 0 (cons 0 20588508 (cons 0 0 (cons 10356982 0 nil))))))) <|
  .cons 1 2 (cons 0 305321039 (cons 0 0 (cons 1807737257 0 (cons 0 0 (cons 0 2446600558 (cons 0 0 (cons 970610528 0 nil))))))) <|
  .cons 1 3 (cons 69903131 0 (cons 0 0 (cons 591058908 0 (cons 0 0 (cons 94128565 0 (cons 0 0 (cons 0 133905104 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 938047 (cons 0 0 (cons 5476337 0 (cons 0 0 (cons 0 6212161 (cons 0 0 (cons 1781988 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 6609358 (cons 0 0 (cons 1592053 0 (cons 0 0 (cons 2711613 0 (cons 0 0 (cons 0 3324766 nil)))))))) <|
  .cons 2 2 (cons 0 1880108509 (cons 0 0 (cons 14035653429 0 (cons 0 0 (cons 17516398038 0 (cons 0 0 (cons 0 10010367792 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 12579186 0 (cons 0 0 (cons 0 366420044 (cons 0 0 (cons 257679297 0 (cons 0 0 (cons 0 82472487 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 34109215 0 (cons 0 0 (cons 0 85012323 (cons 0 0 (cons 115020680 0 (cons 0 0 (cons 0 48693923 nil)))))))) <|
  .cons 3 3 (cons 0 1880108509 (cons 0 0 (cons 14035653429 0 (cons 0 0 (cons 17516398038 0 (cons 0 0 (cons 0 10010367792 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 34109215 (cons 0 0 (cons 85012323 0 (cons 0 0 (cons 0 115020680 (cons 0 0 (cons 48693923 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 12579186 0 (cons 0 0 (cons 0 366420044 (cons 0 0 (cons 257679297 0 (cons 0 0 (cons 0 82472487 nil)))))))) <|
  .cons 4 4 (cons 0 550684 (cons 0 0 (cons 3061545 0 (cons 0 0 (cons 0 2257137 (cons 0 0 (cons 1186697 0 nil))))))) <|
  .cons 5 5 (cons 0 550684 (cons 0 0 (cons 3061545 0 (cons 0 0 (cons 0 2257137 (cons 0 0 (cons 1186697 0 nil))))))) <|
  .nil

noncomputable def n11_t : Row := (cons 0 0 (cons 0 8536457216 nil))
noncomputable def n11_x : Row := nil
noncomputable def n11_p : Row := nil

theorem n11_n : numsOk 25 128 100 8141 (2 ^ 21) tB nil nil n11_t n11_x n11_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n11_1 : checkOne 25 128 112 (cst 12543 0) 512 14 [15, 12, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 1] n11_t n11_x n11_p n11 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n11_2 : checkOne 25 128 114 (cst 12995 0) 512 14 [20, 12, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] n11_t n11_x n11_p n11 = true := by decide +kernel

theorem n11_pos {a : ℝ} (h1 : (7 / 8 : ℝ) ≤ a) (h2 : a ≤ (57 / 64 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 112) (H := 1) (pipeNums_of_ok n11_n (by norm_num) (by norm_num) (by norm_num)) n11_1 n11_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
