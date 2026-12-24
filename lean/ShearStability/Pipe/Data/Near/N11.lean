-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 11
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n33 : Form :=
  .cons 0 0 (cons 17531594 0 (cons 0 0 (cons 46042822 0 (cons 0 0 (cons 0 43168174 (cons 0 0 (cons 16501305 0 nil))))))) <|
  .cons 0 2 (cons 631629879 0 (cons 0 0 (cons 5028320003 0 (cons 0 0 (cons 626900782 0 (cons 0 0 (cons 0 1071614667 nil))))))) <|
  .cons 0 3 (cons 2450847739 0 (cons 0 0 (cons 0 14720442239 (cons 0 0 (cons 20053986452 0 (cons 0 0 (cons 0 7913951638 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 20508742 (cons 0 0 (cons 0 2714084 (cons 0 0 (cons 12375786 0 (cons 0 0 (cons 0 7917717 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2028230 0 (cons 0 0 (cons 0 19385372 (cons 0 0 (cons 27061127 0 (cons 0 0 (cons 0 10109324 nil)))))))) <|
  .cons 1 1 (cons 17531594 0 (cons 0 0 (cons 46042822 0 (cons 0 0 (cons 0 43168174 (cons 0 0 (cons 16501305 0 nil))))))) <|
  .cons 1 2 (cons 0 2450847739 (cons 0 0 (cons 14720442239 0 (cons 0 0 (cons 0 20053986452 (cons 0 0 (cons 7913951638 0 nil))))))) <|
  .cons 1 3 (cons 631629879 0 (cons 0 0 (cons 5028320003 0 (cons 0 0 (cons 626900782 0 (cons 0 0 (cons 0 1071614667 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2028230 (cons 0 0 (cons 19385372 0 (cons 0 0 (cons 0 27061127 (cons 0 0 (cons 10109324 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 20508742 (cons 0 0 (cons 0 2714084 (cons 0 0 (cons 12375786 0 (cons 0 0 (cons 0 7917717 nil)))))))) <|
  .cons 2 2 (cons 0 25135429755 (cons 0 0 (cons 255112778651 0 (cons 0 0 (cons 248508596994 0 (cons 0 0 (cons 0 115969563790 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 124189627 0 (cons 0 0 (cons 0 3161132991 (cons 0 0 (cons 2013840287 0 (cons 0 0 (cons 0 471690924 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 45076093 0 (cons 0 0 (cons 0 103770533 (cons 0 0 (cons 555403915 0 (cons 0 0 (cons 0 366339885 nil)))))))) <|
  .cons 3 3 (cons 0 25135429755 (cons 0 0 (cons 255112778651 0 (cons 0 0 (cons 248508596994 0 (cons 0 0 (cons 0 115969563790 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 45076093 (cons 0 0 (cons 103770533 0 (cons 0 0 (cons 0 555403915 (cons 0 0 (cons 366339885 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 124189627 0 (cons 0 0 (cons 0 3161132991 (cons 0 0 (cons 2013840287 0 (cons 0 0 (cons 0 471690924 nil)))))))) <|
  .cons 4 4 (cons 0 2294201 (cons 0 0 (cons 11786174 0 (cons 0 0 (cons 0 7801785 (cons 0 0 (cons 3520068 0 nil))))))) <|
  .cons 5 5 (cons 0 2294201 (cons 0 0 (cons 11786174 0 (cons 0 0 (cons 0 7801785 (cons 0 0 (cons 3520068 0 nil))))))) <|
  .nil

noncomputable def n33_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n33_x : Row := nil
noncomputable def n33_p : Row := nil

theorem n33_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n33_t n33_x n33_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n33_1 : checkOne 25 256 280 (cst 78399 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2] n33_t n33_x n33_p n33 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n33_2 : checkOne 25 256 282 (cst 79523 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n33_t n33_x n33_p n33 = true := by decide +kernel

theorem n33_pos {a : ℝ} (h1 : (35 / 32 : ℝ) ≤ a) (h2 : a ≤ (141 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 280) (H := 1) (pipeNums_of_ok n33_n (by norm_num) (by norm_num) (by norm_num)) n33_1 n33_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n34 : Form :=
  .cons 0 0 (cons 17434790 0 (cons 0 0 (cons 45831218 0 (cons 0 0 (cons 0 42984030 (cons 0 0 (cons 16308016 0 nil))))))) <|
  .cons 0 2 (cons 632547673 0 (cons 0 0 (cons 5037669983 0 (cons 0 0 (cons 610717757 0 (cons 0 0 (cons 0 1073794812 nil))))))) <|
  .cons 0 3 (cons 2446618723 0 (cons 0 0 (cons 0 14707805456 (cons 0 0 (cons 20056997249 0 (cons 0 0 (cons 0 7923667148 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 20393878 (cons 0 0 (cons 0 2766324 (cons 0 0 (cons 12463539 0 (cons 0 0 (cons 0 7904653 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2020056 0 (cons 0 0 (cons 0 19401811 (cons 0 0 (cons 27175827 0 (cons 0 0 (cons 0 10197016 nil)))))))) <|
  .cons 1 1 (cons 17434790 0 (cons 0 0 (cons 45831218 0 (cons 0 0 (cons 0 42984030 (cons 0 0 (cons 16308016 0 nil))))))) <|
  .cons 1 2 (cons 0 2446618723 (cons 0 0 (cons 14707805456 0 (cons 0 0 (cons 0 20056997249 (cons 0 0 (cons 7923667148 0 nil))))))) <|
  .cons 1 3 (cons 632547673 0 (cons 0 0 (cons 5037669983 0 (cons 0 0 (cons 610717757 0 (cons 0 0 (cons 0 1073794812 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2020056 (cons 0 0 (cons 19401811 0 (cons 0 0 (cons 0 27175827 (cons 0 0 (cons 10197016 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 20393878 (cons 0 0 (cons 0 2766324 (cons 0 0 (cons 12463539 0 (cons 0 0 (cons 0 7904653 nil)))))))) <|
  .cons 2 2 (cons 0 25095630397 (cons 0 0 (cons 255826465615 0 (cons 0 0 (cons 249082019919 0 (cons 0 0 (cons 0 116135811490 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 127040094 0 (cons 0 0 (cons 0 3171248400 (cons 0 0 (cons 2023365095 0 (cons 0 0 (cons 0 472210199 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 42041370 0 (cons 0 0 (cons 0 95846907 (cons 0 0 (cons 555227787 0 (cons 0 0 (cons 0 370948630 nil)))))))) <|
  .cons 3 3 (cons 0 25095630397 (cons 0 0 (cons 255826465615 0 (cons 0 0 (cons 249082019919 0 (cons 0 0 (cons 0 116135811490 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 42041370 (cons 0 0 (cons 95846907 0 (cons 0 0 (cons 0 555227787 (cons 0 0 (cons 370948630 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 127040094 0 (cons 0 0 (cons 0 3171248400 (cons 0 0 (cons 2023365095 0 (cons 0 0 (cons 0 472210199 nil)))))))) <|
  .cons 4 4 (cons 0 2294888 (cons 0 0 (cons 11773082 0 (cons 0 0 (cons 0 7817716 (cons 0 0 (cons 3526689 0 nil))))))) <|
  .cons 5 5 (cons 0 2294888 (cons 0 0 (cons 11773082 0 (cons 0 0 (cons 0 7817716 (cons 0 0 (cons 3526689 0 nil))))))) <|
  .nil

noncomputable def n34_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n34_x : Row := nil
noncomputable def n34_p : Row := nil

theorem n34_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n34_t n34_x n34_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n34_1 : checkOne 25 256 282 (cst 79523 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1] n34_t n34_x n34_p n34 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n34_2 : checkOne 25 256 284 (cst 80655 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n34_t n34_x n34_p n34 = true := by decide +kernel

theorem n34_pos {a : ℝ} (h1 : (141 / 128 : ℝ) ≤ a) (h2 : a ≤ (71 / 64 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 282) (H := 1) (pipeNums_of_ok n34_n (by norm_num) (by norm_num) (by norm_num)) n34_1 n34_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n35 : Form :=
  .cons 0 0 (cons 17336722 0 (cons 0 0 (cons 45626417 0 (cons 0 0 (cons 0 42803464 (cons 0 0 (cons 16115712 0 nil))))))) <|
  .cons 0 2 (cons 633378452 0 (cons 0 0 (cons 5046907805 0 (cons 0 0 (cons 594469491 0 (cons 0 0 (cons 0 1075861640 nil))))))) <|
  .cons 0 3 (cons 2442239218 0 (cons 0 0 (cons 0 14694440630 (cons 0 0 (cons 20059355290 0 (cons 0 0 (cons 0 7933345830 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 20278530 (cons 0 0 (cons 0 2821314 (cons 0 0 (cons 12550420 0 (cons 0 0 (cons 0 7889904 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2011054 0 (cons 0 0 (cons 0 19414985 (cons 0 0 (cons 27289313 0 (cons 0 0 (cons 0 10286133 nil)))))))) <|
  .cons 1 1 (cons 17336722 0 (cons 0 0 (cons 45626417 0 (cons 0 0 (cons 0 42803464 (cons 0 0 (cons 16115712 0 nil))))))) <|
  .cons 1 2 (cons 0 2442239218 (cons 0 0 (cons 14694440630 0 (cons 0 0 (cons 0 20059355290 (cons 0 0 (cons 7933345830 0 nil))))))) <|
  .cons 1 3 (cons 633378452 0 (cons 0 0 (cons 5046907805 0 (cons 0 0 (cons 594469491 0 (cons 0 0 (cons 0 1075861640 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2011054 (cons 0 0 (cons 19414985 0 (cons 0 0 (cons 0 27289313 (cons 0 0 (cons 10286133 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 20278530 (cons 0 0 (cons 0 2821314 (cons 0 0 (cons 12550420 0 (cons 0 0 (cons 0 7889904 nil)))))))) <|
  .cons 2 2 (cons 0 25060895623 (cons 0 0 (cons 256558301235 0 (cons 0 0 (cons 249604911195 0 (cons 0 0 (cons 0 116272335041 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 129880939 0 (cons 0 0 (cons 0 3181042612 (cons 0 0 (cons 2032417987 0 (cons 0 0 (cons 0 472513601 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 38942077 0 (cons 0 0 (cons 0 87617190 (cons 0 0 (cons 554897036 0 (cons 0 0 (cons 0 375669328 nil)))))))) <|
  .cons 3 3 (cons 0 25060895623 (cons 0 0 (cons 256558301235 0 (cons 0 0 (cons 249604911195 0 (cons 0 0 (cons 0 116272335041 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 38942077 (cons 0 0 (cons 87617190 0 (cons 0 0 (cons 0 554897036 (cons 0 0 (cons 375669328 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 129880939 0 (cons 0 0 (cons 0 3181042612 (cons 0 0 (cons 2032417987 0 (cons 0 0 (cons 0 472513601 nil)))))))) <|
  .cons 4 4 (cons 0 2295565 (cons 0 0 (cons 11759635 0 (cons 0 0 (cons 0 7832240 (cons 0 0 (cons 3532426 0 nil))))))) <|
  .cons 5 5 (cons 0 2295565 (cons 0 0 (cons 11759635 0 (cons 0 0 (cons 0 7832240 (cons 0 0 (cons 3532426 0 nil))))))) <|
  .nil

noncomputable def n35_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n35_x : Row := nil
noncomputable def n35_p : Row := nil

theorem n35_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n35_t n35_x n35_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n35_1 : checkOne 25 256 284 (cst 80655 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2] n35_t n35_x n35_p n35 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n35_2 : checkOne 25 256 286 (cst 81795 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n35_t n35_x n35_p n35 = true := by decide +kernel

theorem n35_pos {a : ℝ} (h1 : (71 / 64 : ℝ) ≤ a) (h2 : a ≤ (143 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 284) (H := 1) (pipeNums_of_ok n35_n (by norm_num) (by norm_num) (by norm_num)) n35_1 n35_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
