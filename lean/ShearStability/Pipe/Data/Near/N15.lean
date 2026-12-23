-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 15
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n45 : Form :=
  .cons 0 0 (cons 16300542 0 (cons 0 0 (cons 43925425 0 (cons 0 0 (cons 0 41271004 (cons 0 0 (cons 14336394 0 nil))))))) <|
  .cons 0 2 (cons 637296389 0 (cons 0 0 (cons 5132943814 0 (cons 0 0 (cons 428066313 0 (cons 0 0 (cons 0 1088982789 nil))))))) <|
  .cons 0 3 (cons 2391742263 0 (cons 0 0 (cons 0 14526800184 (cons 0 0 (cons 20052379918 0 (cons 0 0 (cons 0 8029069700 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 19109732 (cons 0 0 (cons 0 3480478 (cons 0 0 (cons 13381722 0 (cons 0 0 (cons 0 7692556 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1885120 0 (cons 0 0 (cons 0 19406016 (cons 0 0 (cons 28378596 0 (cons 0 0 (cons 0 11246225 nil)))))))) <|
  .cons 1 1 (cons 16300542 0 (cons 0 0 (cons 43925425 0 (cons 0 0 (cons 0 41271004 (cons 0 0 (cons 14336394 0 nil))))))) <|
  .cons 1 2 (cons 0 2391742263 (cons 0 0 (cons 14526800184 0 (cons 0 0 (cons 0 20052379918 (cons 0 0 (cons 8029069700 0 nil))))))) <|
  .cons 1 3 (cons 637296389 0 (cons 0 0 (cons 5132943814 0 (cons 0 0 (cons 428066313 0 (cons 0 0 (cons 0 1088982789 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1885120 (cons 0 0 (cons 19406016 0 (cons 0 0 (cons 0 28378596 (cons 0 0 (cons 11246225 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 19109732 (cons 0 0 (cons 0 3480478 (cons 0 0 (cons 13381722 0 (cons 0 0 (cons 0 7692556 nil)))))))) <|
  .cons 2 2 (cons 0 24946269605 (cons 0 0 (cons 264618509204 0 (cons 0 0 (cons 252602253612 0 (cons 0 0 (cons 0 116349412939 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 158046675 0 (cons 0 0 (cons 0 3263379667 (cons 0 0 (cons 2100980699 0 (cons 0 0 (cons 0 466353347 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 5007658 0 (cons 0 0 (cons 8202364 0 (cons 0 0 (cons 546384821 0 (cons 0 0 (cons 0 429571031 nil)))))))) <|
  .cons 3 3 (cons 0 24946269605 (cons 0 0 (cons 264618509204 0 (cons 0 0 (cons 252602253612 0 (cons 0 0 (cons 0 116349412939 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 5007658 (cons 0 0 (cons 0 8202364 (cons 0 0 (cons 0 546384821 (cons 0 0 (cons 429571031 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 158046675 0 (cons 0 0 (cons 0 3263379667 (cons 0 0 (cons 2100980699 0 (cons 0 0 (cons 0 466353347 nil)))))))) <|
  .cons 4 4 (cons 0 2301481 (cons 0 0 (cons 11607684 0 (cons 0 0 (cons 0 7914417 (cons 0 0 (cons 3553441 0 nil))))))) <|
  .cons 5 5 (cons 0 2301481 (cons 0 0 (cons 11607684 0 (cons 0 0 (cons 0 7914417 (cons 0 0 (cons 3553441 0 nil))))))) <|
  .nil

noncomputable def n45_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n45_x : Row := nil
noncomputable def n45_p : Row := nil

theorem n45_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n45_t n45_x n45_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n45_1 : checkOne 25 256 304 (cst 92415 0) 512 14 [11, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1] n45_t n45_x n45_p n45 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n45_2 : checkOne 25 256 306 (cst 93635 0) 512 14 [15, 12, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n45_t n45_x n45_p n45 = true := by decide +kernel

theorem n45_pos {a : ℝ} (h1 : (19 / 16 : ℝ) ≤ a) (h2 : a ≤ (153 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 304) (H := 1) (pipeNums_of_ok n45_n (by norm_num) (by norm_num) (by norm_num)) n45_1 n45_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n46 : Form :=
  .cons 0 0 (cons 16192593 0 (cons 0 0 (cons 43785926 0 (cons 0 0 (cons 0 41145068 (cons 0 0 (cons 14175322 0 nil))))))) <|
  .cons 0 2 (cons 637285862 0 (cons 0 0 (cons 5141026912 0 (cons 0 0 (cons 410804982 0 (cons 0 0 (cons 0 1089374970 nil))))))) <|
  .cons 0 3 (cons 2386158654 0 (cons 0 0 (cons 0 14507119310 (cons 0 0 (cons 20048840925 0 (cons 0 0 (cons 0 8038396442 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 18991798 (cons 0 0 (cons 0 3555131 (cons 0 0 (cons 13460922 0 (cons 0 0 (cons 0 7669254 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1868828 0 (cons 0 0 (cons 0 19391537 (cons 0 0 (cons 28482398 0 (cons 0 0 (cons 0 11347856 nil)))))))) <|
  .cons 1 1 (cons 16192593 0 (cons 0 0 (cons 43785926 0 (cons 0 0 (cons 0 41145068 (cons 0 0 (cons 14175322 0 nil))))))) <|
  .cons 1 2 (cons 0 2386158654 (cons 0 0 (cons 14507119310 0 (cons 0 0 (cons 0 20048840925 (cons 0 0 (cons 8038396442 0 nil))))))) <|
  .cons 1 3 (cons 637285862 0 (cons 0 0 (cons 5141026912 0 (cons 0 0 (cons 410804982 0 (cons 0 0 (cons 0 1089374970 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1868828 (cons 0 0 (cons 19391537 0 (cons 0 0 (cons 0 28482398 (cons 0 0 (cons 11347856 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 18991798 (cons 0 0 (cons 0 3555131 (cons 0 0 (cons 13460922 0 (cons 0 0 (cons 0 7669254 nil)))))))) <|
  .cons 2 2 (cons 0 24954121150 (cons 0 0 (cons 265487565161 0 (cons 0 0 (cons 252697325089 0 (cons 0 0 (cons 0 116240672868 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 160812394 0 (cons 0 0 (cons 0 3270089125 (cons 0 0 (cons 2105781752 0 (cons 0 0 (cons 0 464928591 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 1331379 0 (cons 0 0 (cons 18973730 0 (cons 0 0 (cons 545156693 0 (cons 0 0 (cons 0 435614655 nil)))))))) <|
  .cons 3 3 (cons 0 24954121150 (cons 0 0 (cons 265487565161 0 (cons 0 0 (cons 252697325089 0 (cons 0 0 (cons 0 116240672868 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 1331379 (cons 0 0 (cons 0 18973730 (cons 0 0 (cons 0 545156693 (cons 0 0 (cons 435614655 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 160812394 0 (cons 0 0 (cons 0 3270089125 (cons 0 0 (cons 2105781752 0 (cons 0 0 (cons 0 464928591 nil)))))))) <|
  .cons 4 4 (cons 0 2301973 (cons 0 0 (cons 11590774 0 (cons 0 0 (cons 0 7916756 (cons 0 0 (cons 3552274 0 nil))))))) <|
  .cons 5 5 (cons 0 2301973 (cons 0 0 (cons 11590774 0 (cons 0 0 (cons 0 7916756 (cons 0 0 (cons 3552274 0 nil))))))) <|
  .nil

noncomputable def n46_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n46_x : Row := nil
noncomputable def n46_p : Row := nil

theorem n46_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n46_t n46_x n46_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n46_1 : checkOne 25 256 306 (cst 93635 0) 512 14 [15, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1] n46_t n46_x n46_p n46 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n46_2 : checkOne 25 256 308 (cst 94863 0) 512 14 [15, 12, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n46_t n46_x n46_p n46 = true := by decide +kernel

theorem n46_pos {a : ℝ} (h1 : (153 / 128 : ℝ) ≤ a) (h2 : a ≤ (77 / 64 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 306) (H := 1) (pipeNums_of_ok n46_n (by norm_num) (by norm_num) (by norm_num)) n46_1 n46_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n47 : Form :=
  .cons 0 0 (cons 16084051 0 (cons 0 0 (cons 43651381 0 (cons 0 0 (cons 0 41024215 (cons 0 0 (cons 14017759 0 nil))))))) <|
  .cons 0 2 (cons 637208426 0 (cons 0 0 (cons 5149042752 0 (cons 0 0 (cons 393368863 0 (cons 0 0 (cons 0 1089559261 nil))))))) <|
  .cons 0 3 (cons 2380499643 0 (cons 0 0 (cons 0 14486980697 (cons 0 0 (cons 20044796036 0 (cons 0 0 (cons 0 8047635787 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 18873770 (cons 0 0 (cons 0 3630984 (cons 0 0 (cons 13539373 0 (cons 0 0 (cons 0 7645524 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1851831 0 (cons 0 0 (cons 0 19374578 (cons 0 0 (cons 28584995 0 (cons 0 0 (cons 0 11450192 nil)))))))) <|
  .cons 1 1 (cons 16084051 0 (cons 0 0 (cons 43651381 0 (cons 0 0 (cons 0 41024215 (cons 0 0 (cons 14017759 0 nil))))))) <|
  .cons 1 2 (cons 0 2380499643 (cons 0 0 (cons 14486980697 0 (cons 0 0 (cons 0 20044796036 (cons 0 0 (cons 8047635787 0 nil))))))) <|
  .cons 1 3 (cons 637208426 0 (cons 0 0 (cons 5149042752 0 (cons 0 0 (cons 393368863 0 (cons 0 0 (cons 0 1089559261 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1851831 (cons 0 0 (cons 19374578 0 (cons 0 0 (cons 0 28584995 (cons 0 0 (cons 11450192 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 18873770 (cons 0 0 (cons 0 3630984 (cons 0 0 (cons 13539373 0 (cons 0 0 (cons 0 7645524 nil)))))))) <|
  .cons 2 2 (cons 0 24964848915 (cons 0 0 (cons 266366520593 0 (cons 0 0 (cons 252757583616 0 (cons 0 0 (cons 0 116112501869 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 163562900 0 (cons 0 0 (cons 0 3276525540 (cons 0 0 (cons 2110234076 0 (cons 0 0 (cons 0 463376524 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 2393289 (cons 0 0 (cons 29931389 0 (cons 0 0 (cons 543879600 0 (cons 0 0 (cons 0 441767711 nil)))))))) <|
  .cons 3 3 (cons 0 24964848915 (cons 0 0 (cons 266366520593 0 (cons 0 0 (cons 252757583616 0 (cons 0 0 (cons 0 116112501869 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 2393289 0 (cons 0 0 (cons 0 29931389 (cons 0 0 (cons 0 543879600 (cons 0 0 (cons 441767711 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 163562900 0 (cons 0 0 (cons 0 3276525540 (cons 0 0 (cons 2110234076 0 (cons 0 0 (cons 0 463376524 nil)))))))) <|
  .cons 4 4 (cons 0 2302444 (cons 0 0 (cons 11573565 0 (cons 0 0 (cons 0 7918104 (cons 0 0 (cons 3550573 0 nil))))))) <|
  .cons 5 5 (cons 0 2302444 (cons 0 0 (cons 11573565 0 (cons 0 0 (cons 0 7918104 (cons 0 0 (cons 3550573 0 nil))))))) <|
  .nil

noncomputable def n47_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n47_x : Row := nil
noncomputable def n47_p : Row := nil

theorem n47_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n47_t n47_x n47_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n47_1 : checkOne 25 256 308 (cst 94863 0) 512 14 [15, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1] n47_t n47_x n47_p n47 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n47_2 : checkOne 25 256 310 (cst 96099 0) 512 14 [15, 12, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n47_t n47_x n47_p n47 = true := by decide +kernel

theorem n47_pos {a : ℝ} (h1 : (77 / 64 : ℝ) ≤ a) (h2 : a ≤ (155 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 308) (H := 1) (pipeNums_of_ok n47_n (by norm_num) (by norm_num) (by norm_num)) n47_1 n47_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
