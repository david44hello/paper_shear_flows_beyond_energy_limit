-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 14
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n42 : Form :=
  .cons 0 0 (cons 16620377 0 (cons 0 0 (cons 44375023 0 (cons 0 0 (cons 0 41678931 (cons 0 0 (cons 14839602 0 nil))))))) <|
  .cons 0 2 (cons 636911532 0 (cons 0 0 (cons 5108215272 0 (cons 0 0 (cons 478978815 0 (cons 0 0 (cons 0 1086672677 nil))))))) <|
  .cons 0 3 (cons 2407990636 0 (cons 0 0 (cons 0 14582933767 (cons 0 0 (cons 20059967663 0 (cons 0 0 (cons 0 8000691547 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 19462723 (cons 0 0 (cons 0 3264665 (cons 0 0 (cons 13139730 0 (cons 0 0 (cons 0 7759410 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1929865 0 (cons 0 0 (cons 0 19434727 (cons 0 0 (cons 28060845 0 (cons 0 0 (cons 0 10946453 nil)))))))) <|
  .cons 1 1 (cons 16620377 0 (cons 0 0 (cons 44375023 0 (cons 0 0 (cons 0 41678931 (cons 0 0 (cons 14839602 0 nil))))))) <|
  .cons 1 2 (cons 0 2407990636 (cons 0 0 (cons 14582933767 0 (cons 0 0 (cons 0 20059967663 (cons 0 0 (cons 8000691547 0 nil))))))) <|
  .cons 1 3 (cons 636911532 0 (cons 0 0 (cons 5108215272 0 (cons 0 0 (cons 478978815 0 (cons 0 0 (cons 0 1086672677 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1929865 (cons 0 0 (cons 19434727 0 (cons 0 0 (cons 0 28060845 (cons 0 0 (cons 10946453 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 19462723 (cons 0 0 (cons 0 3264665 (cons 0 0 (cons 13139730 0 (cons 0 0 (cons 0 7759410 nil)))))))) <|
  .cons 2 2 (cons 0 24941446772 (cons 0 0 (cons 262074000588 0 (cons 0 0 (cons 252103550271 0 (cons 0 0 (cons 0 116555482415 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 149674598 0 (cons 0 0 (cons 0 3241606767 (cons 0 0 (cons 2084425888 0 (cons 0 0 (cons 0 469816142 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 15737869 0 (cons 0 0 (cons 0 22920493 (cons 0 0 (cons 549736293 0 (cons 0 0 (cons 0 412128456 nil)))))))) <|
  .cons 3 3 (cons 0 24941446772 (cons 0 0 (cons 262074000588 0 (cons 0 0 (cons 252103550271 0 (cons 0 0 (cons 0 116555482415 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 15737869 (cons 0 0 (cons 22920493 0 (cons 0 0 (cons 0 549736293 (cons 0 0 (cons 412128456 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 149674598 0 (cons 0 0 (cons 0 3241606767 (cons 0 0 (cons 2084425888 0 (cons 0 0 (cons 0 469816142 nil)))))))) <|
  .cons 4 4 (cons 0 2299889 (cons 0 0 (cons 11656582 0 (cons 0 0 (cons 0 7901272 (cons 0 0 (cons 3553600 0 nil))))))) <|
  .cons 5 5 (cons 0 2299889 (cons 0 0 (cons 11656582 0 (cons 0 0 (cons 0 7901272 (cons 0 0 (cons 3553600 0 nil))))))) <|
  .nil

noncomputable def n42_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n42_x : Row := nil
noncomputable def n42_p : Row := nil

theorem n42_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n42_t n42_x n42_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n42_1 : checkOne 25 256 298 (cst 88803 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1] n42_t n42_x n42_p n42 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n42_2 : checkOne 25 256 300 (cst 89999 0) 512 14 [15, 12, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n42_t n42_x n42_p n42 = true := by decide +kernel

theorem n42_pos {a : ℝ} (h1 : (149 / 128 : ℝ) ≤ a) (h2 : a ≤ (75 / 64 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 298) (H := 1) (pipeNums_of_ok n42_n (by norm_num) (by norm_num) (by norm_num)) n42_1 n42_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n43 : Form :=
  .cons 0 0 (cons 16514480 0 (cons 0 0 (cons 44219831 0 (cons 0 0 (cons 0 41537972 (cons 0 0 (cons 14668644 0 nil))))))) <|
  .cons 0 2 (cons 637110758 0 (cons 0 0 (cons 5116545267 0 (cons 0 0 (cons 462136498 0 (cons 0 0 (cons 0 1087620832 nil))))))) <|
  .cons 0 3 (cons 2402663487 0 (cons 0 0 (cons 0 14564724636 (cons 0 0 (cons 20057944231 0 (cons 0 0 (cons 0 8010205497 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 19345220 (cons 0 0 (cons 0 3335149 (cons 0 0 (cons 13221118 0 (cons 0 0 (cons 0 7737688 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1915629 0 (cons 0 0 (cons 0 19427602 (cons 0 0 (cons 28167740 0 (cons 0 0 (cons 0 11045439 nil)))))))) <|
  .cons 1 1 (cons 16514480 0 (cons 0 0 (cons 44219831 0 (cons 0 0 (cons 0 41537972 (cons 0 0 (cons 14668644 0 nil))))))) <|
  .cons 1 2 (cons 0 2402663487 (cons 0 0 (cons 14564724636 0 (cons 0 0 (cons 0 20057944231 (cons 0 0 (cons 8010205497 0 nil))))))) <|
  .cons 1 3 (cons 637110758 0 (cons 0 0 (cons 5116545267 0 (cons 0 0 (cons 462136498 0 (cons 0 0 (cons 0 1087620832 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1915629 (cons 0 0 (cons 19427602 0 (cons 0 0 (cons 0 28167740 (cons 0 0 (cons 11045439 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 19345220 (cons 0 0 (cons 0 3335149 (cons 0 0 (cons 13221118 0 (cons 0 0 (cons 0 7737688 nil)))))))) <|
  .cons 2 2 (cons 0 24939778586 (cons 0 0 (cons 262911364843 0 (cons 0 0 (cons 252305908803 0 (cons 0 0 (cons 0 116507224106 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 152476216 0 (cons 0 0 (cons 0 3249139364 (cons 0 0 (cons 2090308977 0 (cons 0 0 (cons 0 468802045 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 12211724 0 (cons 0 0 (cons 0 12752272 (cons 0 0 (cons 548679128 0 (cons 0 0 (cons 0 417825199 nil)))))))) <|
  .cons 3 3 (cons 0 24939778586 (cons 0 0 (cons 262911364843 0 (cons 0 0 (cons 252305908803 0 (cons 0 0 (cons 0 116507224106 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 12211724 (cons 0 0 (cons 12752272 0 (cons 0 0 (cons 0 548679128 (cons 0 0 (cons 417825199 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 152476216 0 (cons 0 0 (cons 0 3249139364 (cons 0 0 (cons 2090308977 0 (cons 0 0 (cons 0 468802045 nil)))))))) <|
  .cons 4 4 (cons 0 2300439 (cons 0 0 (cons 11640591 0 (cons 0 0 (cons 0 7906696 (cons 0 0 (cons 3554118 0 nil))))))) <|
  .cons 5 5 (cons 0 2300439 (cons 0 0 (cons 11640591 0 (cons 0 0 (cons 0 7906696 (cons 0 0 (cons 3554118 0 nil))))))) <|
  .nil

noncomputable def n43_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n43_x : Row := nil
noncomputable def n43_p : Row := nil

theorem n43_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n43_t n43_x n43_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n43_1 : checkOne 25 256 300 (cst 89999 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1] n43_t n43_x n43_p n43 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n43_2 : checkOne 25 256 302 (cst 91203 0) 512 14 [15, 12, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n43_t n43_x n43_p n43 = true := by decide +kernel

theorem n43_pos {a : ℝ} (h1 : (75 / 64 : ℝ) ≤ a) (h2 : a ≤ (151 / 128 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 300) (H := 1) (pipeNums_of_ok n43_n (by norm_num) (by norm_num) (by norm_num)) n43_1 n43_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n44 : Form :=
  .cons 0 0 (cons 16407852 0 (cons 0 0 (cons 44070014 0 (cons 0 0 (cons 0 41401985 (cons 0 0 (cons 14500870 0 nil))))))) <|
  .cons 0 2 (cons 637238526 0 (cons 0 0 (cons 5124785747 0 (cons 0 0 (cons 445171055 0 (cons 0 0 (cons 0 1088394369 nil))))))) <|
  .cons 0 3 (cons 2397245579 0 (cons 0 0 (cons 0 14546007532 (cons 0 0 (cons 20055414386 0 (cons 0 0 (cons 0 8019668637 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 19227548 (cons 0 0 (cons 0 3407119 (cons 0 0 (cons 13301784 0 (cons 0 0 (cons 0 7715385 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1900717 0 (cons 0 0 (cons 0 19418033 (cons 0 0 (cons 28273682 0 (cons 0 0 (cons 0 11145390 nil)))))))) <|
  .cons 1 1 (cons 16407852 0 (cons 0 0 (cons 44070014 0 (cons 0 0 (cons 0 41401985 (cons 0 0 (cons 14500870 0 nil))))))) <|
  .cons 1 2 (cons 0 2397245579 (cons 0 0 (cons 14546007532 0 (cons 0 0 (cons 0 20055414386 (cons 0 0 (cons 8019668637 0 nil))))))) <|
  .cons 1 3 (cons 637238526 0 (cons 0 0 (cons 5124785747 0 (cons 0 0 (cons 445171055 0 (cons 0 0 (cons 0 1088394369 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1900717 (cons 0 0 (cons 19418033 0 (cons 0 0 (cons 0 28273682 (cons 0 0 (cons 11145390 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 19227548 (cons 0 0 (cons 0 3407119 (cons 0 0 (cons 13301784 0 (cons 0 0 (cons 0 7715385 nil)))))))) <|
  .cons 2 2 (cons 0 24941438553 (cons 0 0 (cons 263759661154 0 (cons 0 0 (cons 252471948801 0 (cons 0 0 (cons 0 116438390705 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 155267416 0 (cons 0 0 (cons 0 3256396664 (cons 0 0 (cons 2095825136 0 (cons 0 0 (cons 0 467646116 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 8634717 0 (cons 0 0 (cons 0 2375453 (cons 0 0 (cons 547560370 0 (cons 0 0 (cons 0 423640226 nil)))))))) <|
  .cons 3 3 (cons 0 24941438553 (cons 0 0 (cons 263759661154 0 (cons 0 0 (cons 252471948801 0 (cons 0 0 (cons 0 116438390705 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 8634717 (cons 0 0 (cons 2375453 0 (cons 0 0 (cons 0 547560370 (cons 0 0 (cons 423640226 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 155267416 0 (cons 0 0 (cons 0 3256396664 (cons 0 0 (cons 2095825136 0 (cons 0 0 (cons 0 467646116 nil)))))))) <|
  .cons 4 4 (cons 0 2300970 (cons 0 0 (cons 11624291 0 (cons 0 0 (cons 0 7911071 (cons 0 0 (cons 3554060 0 nil))))))) <|
  .cons 5 5 (cons 0 2300970 (cons 0 0 (cons 11624291 0 (cons 0 0 (cons 0 7911071 (cons 0 0 (cons 3554060 0 nil))))))) <|
  .nil

noncomputable def n44_t : Row := (cons 0 0 (cons 0 68291657728 nil))
noncomputable def n44_x : Row := nil
noncomputable def n44_p : Row := nil

theorem n44_n : numsOk 25 256 100 8141 (2 ^ 21) tB nil nil n44_t n44_x n44_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n44_1 : checkOne 25 256 302 (cst 91203 0) 512 14 [11, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2] n44_t n44_x n44_p n44 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n44_2 : checkOne 25 256 304 (cst 92415 0) 512 14 [15, 12, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] n44_t n44_x n44_p n44 = true := by decide +kernel

theorem n44_pos {a : ℝ} (h1 : (151 / 128 : ℝ) ≤ a) (h2 : a ≤ (19 / 16 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 302) (H := 1) (pipeNums_of_ok n44_n (by norm_num) (by norm_num) (by norm_num)) n44_1 n44_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
