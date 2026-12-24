-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 12
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n36 : Form :=
  .cons 0 0 (cons 17237462 0 (cons 0 0 (cons 45428582 0 (cons 0 0 (cons 0 42627981 (cons 0 0 (cons 15925701 0 nil))))))) <|
  .cons 0 2 (cons 634124208 0 (cons 0 0 (cons 5056019576 0 (cons 0 0 (cons 578166945 0 (cons 0 0 (cons 0 1077806572 nil))))))) <|
  .cons 0 3 (cons 2437717508 0 (cons 0 0 (cons 0 14680382651 (cons 0 0 (cons 20061109699 0 (cons 0 0 (cons 0 7943012034 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 20162851 (cons 0 0 (cons 0 2878587 (cons 0 0 (cons 12636650 0 (cons 0 0 (cons 0 7874043 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 2001407 0 (cons 0 0 (cons 0 19425475 (cons 0 0 (cons 27401938 0 (cons 0 0 (cons 0 10376616 nil)))))))) <|
  .cons 1 1 (cons 17237462 0 (cons 0 0 (cons 45428582 0 (cons 0 0 (cons 0 42627981 (cons 0 0 (cons 15925701 0 nil))))))) <|
  .cons 1 2 (cons 0 2437717508 (cons 0 0 (cons 14680382651 0 (cons 0 0 (cons 0 20061109699 (cons 0 0 (cons 7943012034 0 nil))))))) <|
  .cons 1 3 (cons 634124208 0 (cons 0 0 (cons 5056019576 0 (cons 0 0 (cons 578166945 0 (cons 0 0 (cons 0 1077806572 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 2001407 (cons 0 0 (cons 19425475 0 (cons 0 0 (cons 0 27401938 (cons 0 0 (cons 10376616 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 20162851 (cons 0 0 (cons 0 2878587 (cons 0 0 (cons 12636650 0 (cons 0 0 (cons 0 7874043 nil)))))))) <|
  .cons 2 2 (cons 0 25030978568 (cons 0 0 (cons 257305394110 0 (cons 0 0 (cons 250084220436 0 (cons 0 0 (cons 0 116383528854 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 132720318 0 (cons 0 0 (cons 0 3190547140 (cons 0 0 (cons 2041053059 0 (cons 0 0 (cons 0 472635230 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 35788704 0 (cons 0 0 (cons 0 79120833 (cons 0 0 (cons 554449030 0 (cons 0 0 (cons 0 380510008 nil)))))))) <|
  .cons 3 3 (cons 0 25030978568 (cons 0 0 (cons 257305394110 0 (cons 0 0 (cons 250084220436 0 (cons 0 0 (cons 0 116383528854 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 35788704 (cons 0 0 (cons 79120833 0 (cons 0 0 (cons 0 554449030 (cons 0 0 (cons 380510008 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 132720318 0 (cons 0 0 (cons 0 3190547140 (cons 0 0 (cons 2041053059 0 (cons 0 0 (cons 0 472635230 nil)))))))) <|
  .cons 4 4 (cons 0 2296229 (cons 0 0 (cons 11745871 0 (cons 0 0 (cons 0 7845566 (cons 0 0 (cons 3537451 0 nil))))))) <|
  .cons 5 5 (cons 0 2296229 (cons 0 0 (cons 11745871 0 (cons 0 0 (cons 0 7845566 (cons 0 0 (cons 3537451 0 nil))))))) <|
  .nil

noncomputable def n36_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n36_x : Row := nil
noncomputable def n36_p : Row := nil

theorem n36_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n36_t n36_x n36_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n36_1 : checkOne 25 256 286 (cst 81795 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2] n36_t n36_x n36_p n36 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n36_2 : checkOne 25 256 288 (cst 82943 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n36_t n36_x n36_p n36 = true := by decide +kernel

theorem n36_pos {a : ℝ} (h1 : (143 / 128 : ℝ) ≤ a) (h2 : a ≤ (9 / 8 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 286) (H := 1) (pipeNums_of_ok n36_n (by norm_num) (by norm_num) (by norm_num)) n36_1 n36_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n37 : Form :=
  .cons 0 0 (cons 17137076 0 (cons 0 0 (cons 45237464 0 (cons 0 0 (cons 0 42457502 (cons 0 0 (cons 15738078 0 nil))))))) <|
  .cons 0 2 (cons 634786719 0 (cons 0 0 (cons 5065007465 0 (cons 0 0 (cons 561808699 0 (cons 0 0 (cons 0 1079626612 nil))))))) <|
  .cons 0 3 (cons 2433060826 0 (cons 0 0 (cons 0 14665659079 (cons 0 0 (cons 20062281966 0 (cons 0 0 (cons 0 7952667130 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 20046854 (cons 0 0 (cons 0 2938046 (cons 0 0 (cons 12722216 0 (cons 0 0 (cons 0 7857140 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1991114 0 (cons 0 0 (cons 0 19433339 (cons 0 0 (cons 27513744 0 (cons 0 0 (cons 0 10468447 nil)))))))) <|
  .cons 1 1 (cons 17137076 0 (cons 0 0 (cons 45237464 0 (cons 0 0 (cons 0 42457502 (cons 0 0 (cons 15738078 0 nil))))))) <|
  .cons 1 2 (cons 0 2433060826 (cons 0 0 (cons 14665659079 0 (cons 0 0 (cons 0 20062281966 (cons 0 0 (cons 7952667130 0 nil))))))) <|
  .cons 1 3 (cons 634786719 0 (cons 0 0 (cons 5065007465 0 (cons 0 0 (cons 561808699 0 (cons 0 0 (cons 0 1079626612 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1991114 (cons 0 0 (cons 19433339 0 (cons 0 0 (cons 0 27513744 (cons 0 0 (cons 10468447 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 20046854 (cons 0 0 (cons 0 2938046 (cons 0 0 (cons 12722216 0 (cons 0 0 (cons 0 7857140 nil)))))))) <|
  .cons 2 2 (cons 0 25005672279 (cons 0 0 (cons 258067097086 0 (cons 0 0 (cons 250521057700 0 (cons 0 0 (cons 0 116470070012 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 135557425 0 (cons 0 0 (cons 0 3199764117 (cons 0 0 (cons 2049275925 0 (cons 0 0 (cons 0 472579661 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 32581111 0 (cons 0 0 (cons 0 70364085 (cons 0 0 (cons 553891912 0 (cons 0 0 (cons 0 385472315 nil)))))))) <|
  .cons 3 3 (cons 0 25005672279 (cons 0 0 (cons 258067097086 0 (cons 0 0 (cons 250521057700 0 (cons 0 0 (cons 0 116470070012 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 32581111 (cons 0 0 (cons 70364085 0 (cons 0 0 (cons 0 553891912 (cons 0 0 (cons 385472315 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 135557425 0 (cons 0 0 (cons 0 3199764117 (cons 0 0 (cons 2049275925 0 (cons 0 0 (cons 0 472579661 nil)))))))) <|
  .cons 4 4 (cons 0 2296879 (cons 0 0 (cons 11731788 0 (cons 0 0 (cons 0 7857707 (cons 0 0 (cons 3541781 0 nil))))))) <|
  .cons 5 5 (cons 0 2296879 (cons 0 0 (cons 11731788 0 (cons 0 0 (cons 0 7857707 (cons 0 0 (cons 3541781 0 nil))))))) <|
  .nil

noncomputable def n37_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n37_x : Row := nil
noncomputable def n37_p : Row := nil

theorem n37_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n37_t n37_x n37_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n37_1 : checkOne 25 256 288 (cst 82943 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2] n37_t n37_x n37_p n37 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n37_2 : checkOne 25 256 290 (cst 84099 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] n37_t n37_x n37_p n37 = true := by decide +kernel

theorem n37_pos {a : ℝ} (h1 : (9 / 8 : ℝ) ≤ a) (h2 : a ≤ (145 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 288) (H := 1) (pipeNums_of_ok n37_n (by norm_num) (by norm_num) (by norm_num)) n37_1 n37_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n38 : Form :=
  .cons 0 0 (cons 17035626 0 (cons 0 0 (cons 45052833 0 (cons 0 0 (cons 0 42291972 (cons 0 0 (cons 15552947 0 nil))))))) <|
  .cons 0 2 (cons 635367749 0 (cons 0 0 (cons 5073874377 0 (cons 0 0 (cons 545391070 0 (cons 0 0 (cons 0 1081317654 nil))))))) <|
  .cons 0 3 (cons 2428276197 0 (cons 0 0 (cons 0 14650296238 (cons 0 0 (cons 20062890731 0 (cons 0 0 (cons 0 7962310519 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 19930554 (cons 0 0 (cons 0 2999594 (cons 0 0 (cons 12807106 0 (cons 0 0 (cons 0 7839264 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1980173 0 (cons 0 0 (cons 0 19438626 (cons 0 0 (cons 27624757 0 (cons 0 0 (cons 0 10561595 nil)))))))) <|
  .cons 1 1 (cons 17035626 0 (cons 0 0 (cons 45052833 0 (cons 0 0 (cons 0 42291972 (cons 0 0 (cons 15552947 0 nil))))))) <|
  .cons 1 2 (cons 0 2428276197 (cons 0 0 (cons 14650296238 0 (cons 0 0 (cons 0 20062890731 (cons 0 0 (cons 7962310519 0 nil))))))) <|
  .cons 1 3 (cons 635367749 0 (cons 0 0 (cons 5073874377 0 (cons 0 0 (cons 545391070 0 (cons 0 0 (cons 0 1081317654 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1980173 (cons 0 0 (cons 19438626 0 (cons 0 0 (cons 0 27624757 (cons 0 0 (cons 10561595 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 19930554 (cons 0 0 (cons 0 2999594 (cons 0 0 (cons 12807106 0 (cons 0 0 (cons 0 7839264 nil)))))))) <|
  .cons 2 2 (cons 0 24984774984 (cons 0 0 (cons 258842786900 0 (cons 0 0 (cons 250916490149 0 (cons 0 0 (cons 0 116532623202 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 138391370 0 (cons 0 0 (cons 0 3208695657 (cons 0 0 (cons 2057092589 0 (cons 0 0 (cons 0 472351680 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 29319363 0 (cons 0 0 (cons 0 61353656 (cons 0 0 (cons 553233621 0 (cons 0 0 (cons 0 390557362 nil)))))))) <|
  .cons 3 3 (cons 0 24984774984 (cons 0 0 (cons 258842786900 0 (cons 0 0 (cons 250916490149 0 (cons 0 0 (cons 0 116532623202 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 29319363 (cons 0 0 (cons 61353656 0 (cons 0 0 (cons 0 553233621 (cons 0 0 (cons 390557362 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 138391370 0 (cons 0 0 (cons 0 3208695657 (cons 0 0 (cons 2057092589 0 (cons 0 0 (cons 0 472351680 nil)))))))) <|
  .cons 4 4 (cons 0 2297513 (cons 0 0 (cons 11717386 0 (cons 0 0 (cons 0 7868681 (cons 0 0 (cons 3545432 0 nil))))))) <|
  .cons 5 5 (cons 0 2297513 (cons 0 0 (cons 11717386 0 (cons 0 0 (cons 0 7868681 (cons 0 0 (cons 3545432 0 nil))))))) <|
  .nil

noncomputable def n38_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n38_x : Row := nil
noncomputable def n38_p : Row := nil

theorem n38_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n38_t n38_x n38_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n38_1 : checkOne 25 256 290 (cst 84099 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1] n38_t n38_x n38_p n38 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n38_2 : checkOne 25 256 292 (cst 85263 0) 512 14 [15, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n38_t n38_x n38_p n38 = true := by decide +kernel

theorem n38_pos {a : ℝ} (h1 : (145 / 128 : ℝ) ≤ a) (h2 : a ≤ (73 / 64 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 290) (H := 1) (pipeNums_of_ok n38_n (by norm_num) (by norm_num) (by norm_num)) n38_1 n38_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
