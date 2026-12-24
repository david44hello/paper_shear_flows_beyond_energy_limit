-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The pipe near the critical wavevector, part 2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Near

open ShearStability.Tube Row

noncomputable def n6 : Form :=
  .cons 0 0 (cons 312045 0 (cons 0 0 (cons 841847 0 (cons 0 0 (cons 0 763885 (cons 0 0 (cons 49929 0 nil))))))) <|
  .cons 0 2 (cons 960970 0 (cons 0 0 (cons 4189421 0 (cons 0 0 (cons 10992496 0 (cons 0 0 (cons 0 11089779 nil))))))) <|
  .cons 0 3 (cons 4707477 0 (cons 0 0 (cons 0 32343437 (cons 0 0 (cons 49827498 0 (cons 0 0 (cons 0 22776111 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 418822 (cons 0 0 (cons 217656 0 (cons 0 0 (cons 34766 0 (cons 0 0 (cons 0 65716 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 113290 0 (cons 0 0 (cons 0 514969 (cons 0 0 (cons 649136 0 (cons 0 0 (cons 0 253523 nil)))))))) <|
  .cons 1 1 (cons 312045 0 (cons 0 0 (cons 841847 0 (cons 0 0 (cons 0 763885 (cons 0 0 (cons 49929 0 nil))))))) <|
  .cons 1 2 (cons 0 4707477 (cons 0 0 (cons 32343437 0 (cons 0 0 (cons 0 49827498 (cons 0 0 (cons 22776111 0 nil))))))) <|
  .cons 1 3 (cons 960970 0 (cons 0 0 (cons 4189421 0 (cons 0 0 (cons 10992496 0 (cons 0 0 (cons 0 11089779 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 113290 (cons 0 0 (cons 514969 0 (cons 0 0 (cons 0 649136 (cons 0 0 (cons 253523 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 418822 (cons 0 0 (cons 217656 0 (cons 0 0 (cons 34766 0 (cons 0 0 (cons 0 65716 nil)))))))) <|
  .cons 2 2 (cons 0 8359571 (cons 0 0 (cons 36378439 0 (cons 0 0 (cons 85337099 0 (cons 0 0 (cons 0 56591855 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 524950 0 (cons 0 0 (cons 0 4996326 (cons 0 0 (cons 2813253 0 (cons 0 0 (cons 64608 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 242449 0 (cons 0 0 (cons 0 157264 (cons 0 0 (cons 2003543 0 (cons 0 0 (cons 0 1882086 nil)))))))) <|
  .cons 3 3 (cons 0 8359571 (cons 0 0 (cons 36378439 0 (cons 0 0 (cons 85337099 0 (cons 0 0 (cons 0 56591855 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 242449 (cons 0 0 (cons 157264 0 (cons 0 0 (cons 0 2003543 (cons 0 0 (cons 1882086 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 524950 0 (cons 0 0 (cons 0 4996326 (cons 0 0 (cons 2813253 0 (cons 0 0 (cons 64608 0 nil)))))))) <|
  .cons 4 4 (cons 0 30302 (cons 0 0 (cons 150435 0 (cons 0 0 (cons 0 91638 (cons 0 0 (cons 47760 0 nil))))))) <|
  .cons 5 5 (cons 0 30302 (cons 0 0 (cons 150435 0 (cons 0 0 (cons 0 91638 (cons 0 0 (cons 47760 0 nil))))))) <|
  .nil

noncomputable def n6_t : Row := (cons 0 0 (cons 0 133382144 nil))
noncomputable def n6_x : Row := nil
noncomputable def n6_p : Row := nil

theorem n6_n : numsOk 25 32 100 8141 (2 ^ 21) tB nil nil n6_t n6_x n6_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n6_1 : checkOne 25 32 22 (cst 483 0) 512 14 [20, 16, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 13, 10, 11, 12, 9, 9, 9, 9, 6, 6, 6, 6, 6, 4, 4, 3, 1] n6_t n6_x n6_p n6 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n6_2 : checkOne 25 32 24 (cst 575 0) 512 14 [27, 22, 18, 20, 16, 18, 20, 22, 18, 20, 16, 18, 15, 12, 13, 10, 11, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3] n6_t n6_x n6_p n6 = true := by decide +kernel

theorem n6_pos {a : ℝ} (h1 : (11 / 16 : ℝ) ≤ a) (h2 : a ≤ (3 / 4 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 22) (H := 1) (pipeNums_of_ok n6_n (by norm_num) (by norm_num) (by norm_num)) n6_1 n6_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n7 : Form :=
  .cons 0 0 (cons 1197527 0 (cons 0 0 (cons 4504201 0 (cons 0 0 (cons 0 5485607 (cons 0 0 (cons 2323186 0 nil))))))) <|
  .cons 0 2 (cons 7701458 0 (cons 0 0 (cons 57416051 0 (cons 0 0 (cons 44637643 0 (cons 0 0 (cons 0 47511639 nil))))))) <|
  .cons 0 3 (cons 36740298 0 (cons 0 0 (cons 0 230332990 (cons 0 0 (cons 328135946 0 (cons 0 0 (cons 0 138584604 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1789820 (cons 0 0 (cons 689573 0 (cons 0 0 (cons 531136 0 (cons 0 0 (cons 0 743015 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 360459 0 (cons 0 0 (cons 0 1725846 (cons 0 0 (cons 1977465 0 (cons 0 0 (cons 0 637593 nil)))))))) <|
  .cons 1 1 (cons 1197527 0 (cons 0 0 (cons 4504201 0 (cons 0 0 (cons 0 5485607 (cons 0 0 (cons 2323186 0 nil))))))) <|
  .cons 1 2 (cons 0 36740298 (cons 0 0 (cons 230332990 0 (cons 0 0 (cons 0 328135946 (cons 0 0 (cons 138584604 0 nil))))))) <|
  .cons 1 3 (cons 7701458 0 (cons 0 0 (cons 57416051 0 (cons 0 0 (cons 44637643 0 (cons 0 0 (cons 0 47511639 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 360459 (cons 0 0 (cons 1725846 0 (cons 0 0 (cons 0 1977465 (cons 0 0 (cons 637593 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1789820 (cons 0 0 (cons 689573 0 (cons 0 0 (cons 531136 0 (cons 0 0 (cons 0 743015 nil)))))))) <|
  .cons 2 2 (cons 0 137570935 (cons 0 0 (cons 759715409 0 (cons 0 0 (cons 1225173983 0 (cons 0 0 (cons 0 792561782 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 2695286 0 (cons 0 0 (cons 0 43654057 (cons 0 0 (cons 29079894 0 (cons 0 0 (cons 0 6409586 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 4745671 0 (cons 0 0 (cons 0 10633994 (cons 0 0 (cons 17677741 0 (cons 0 0 (cons 0 9952045 nil)))))))) <|
  .cons 3 3 (cons 0 137570935 (cons 0 0 (cons 759715409 0 (cons 0 0 (cons 1225173983 0 (cons 0 0 (cons 0 792561782 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 4745671 (cons 0 0 (cons 10633994 0 (cons 0 0 (cons 0 17677741 (cons 0 0 (cons 9952045 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 2695286 0 (cons 0 0 (cons 0 43654057 (cons 0 0 (cons 29079894 0 (cons 0 0 (cons 0 6409586 nil)))))))) <|
  .cons 4 4 (cons 0 129589 (cons 0 0 (cons 724568 0 (cons 0 0 (cons 0 526210 (cons 0 0 (cons 282219 0 nil))))))) <|
  .cons 5 5 (cons 0 129589 (cons 0 0 (cons 724568 0 (cons 0 0 (cons 0 526210 (cons 0 0 (cons 282219 0 nil))))))) <|
  .nil

noncomputable def n7_t : Row := (cons 0 0 (cons 0 1067057152 nil))
noncomputable def n7_x : Row := nil
noncomputable def n7_p : Row := nil

theorem n7_n : numsOk 25 64 100 8141 (2 ^ 21) tB nil nil n7_t n7_x n7_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n7_1 : checkOne 25 64 48 (cst 2303 0) 512 14 [20, 16, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 3, 2] n7_t n7_x n7_p n7 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n7_2 : checkOne 25 64 50 (cst 2499 0) 512 14 [27, 16, 18, 15, 12, 13, 14, 15, 12, 13, 14, 15, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4] n7_t n7_x n7_p n7 = true := by decide +kernel

theorem n7_pos {a : ℝ} (h1 : (3 / 4 : ℝ) ≤ a) (h2 : a ≤ (25 / 32 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 48) (H := 1) (pipeNums_of_ok n7_n (by norm_num) (by norm_num) (by norm_num)) n7_1 n7_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

noncomputable def n8 : Form :=
  .cons 0 0 (cons 1186781 0 (cons 0 0 (cons 4556105 0 (cons 0 0 (cons 0 5872512 (cons 0 0 (cons 2608387 0 nil))))))) <|
  .cons 0 2 (cons 7938676 0 (cons 0 0 (cons 60305949 0 (cons 0 0 (cons 39864185 0 (cons 0 0 (cons 0 45095841 nil))))))) <|
  .cons 0 3 (cons 36822163 0 (cons 0 0 (cons 0 229157971 (cons 0 0 (cons 326360101 0 (cons 0 0 (cons 0 138048494 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 1801598 (cons 0 0 (cons 769613 0 (cons 0 0 (cons 611228 0 (cons 0 0 (cons 0 862576 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 371689 0 (cons 0 0 (cons 0 1763658 (cons 0 0 (cons 1985432 0 (cons 0 0 (cons 0 617572 nil)))))))) <|
  .cons 1 1 (cons 1186781 0 (cons 0 0 (cons 4556105 0 (cons 0 0 (cons 0 5872512 (cons 0 0 (cons 2608387 0 nil))))))) <|
  .cons 1 2 (cons 0 36822163 (cons 0 0 (cons 229157971 0 (cons 0 0 (cons 0 326360101 (cons 0 0 (cons 138048494 0 nil))))))) <|
  .cons 1 3 (cons 7938676 0 (cons 0 0 (cons 60305949 0 (cons 0 0 (cons 39864185 0 (cons 0 0 (cons 0 45095841 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 371689 (cons 0 0 (cons 1763658 0 (cons 0 0 (cons 0 1985432 (cons 0 0 (cons 617572 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 1801598 (cons 0 0 (cons 769613 0 (cons 0 0 (cons 611228 0 (cons 0 0 (cons 0 862576 nil)))))))) <|
  .cons 2 2 (cons 0 134565274 (cons 0 0 (cons 757287089 0 (cons 0 0 (cons 1304516796 0 (cons 0 0 (cons 0 852123207 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 2817851 0 (cons 0 0 (cons 0 45344143 (cons 0 0 (cons 32266664 0 (cons 0 0 (cons 0 8334017 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 5249438 0 (cons 0 0 (cons 0 12483499 (cons 0 0 (cons 19394681 0 (cons 0 0 (cons 0 10306446 nil)))))))) <|
  .cons 3 3 (cons 0 134565274 (cons 0 0 (cons 757287089 0 (cons 0 0 (cons 1304516796 0 (cons 0 0 (cons 0 852123207 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 5249438 (cons 0 0 (cons 12483499 0 (cons 0 0 (cons 0 19394681 (cons 0 0 (cons 10306446 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 2817851 0 (cons 0 0 (cons 0 45344143 (cons 0 0 (cons 32266664 0 (cons 0 0 (cons 0 8334017 nil)))))))) <|
  .cons 4 4 (cons 0 129891 (cons 0 0 (cons 734611 0 (cons 0 0 (cons 0 574619 (cons 0 0 (cons 316867 0 nil))))))) <|
  .cons 5 5 (cons 0 129891 (cons 0 0 (cons 734611 0 (cons 0 0 (cons 0 574619 (cons 0 0 (cons 316867 0 nil))))))) <|
  .nil

noncomputable def n8_t : Row := (cons 0 0 (cons 0 1067057152 nil))
noncomputable def n8_x : Row := nil
noncomputable def n8_p : Row := nil

theorem n8_n : numsOk 25 64 100 8141 (2 ^ 21) tB nil nil n8_t n8_x n8_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n8_1 : checkOne 25 64 50 (cst 2499 0) 512 14 [20, 16, 13, 10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 3, 1] n8_t n8_x n8_p n8 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem n8_2 : checkOne 25 64 52 (cst 2703 0) 512 14 [27, 16, 13, 14, 15, 12, 13, 14, 15, 12, 13, 14, 11, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] n8_t n8_x n8_p n8 = true := by decide +kernel

theorem n8_pos {a : ℝ} (h1 : (25 / 32 : ℝ) ≤ a) (h2 : a ≤ (13 / 16 : ℝ)) : ModePos ((100 : ℕ) / (8141 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 50) (H := 1) (pipeNums_of_ok n8_n (by norm_num) (by norm_num) (by norm_num)) n8_1 n8_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Near
