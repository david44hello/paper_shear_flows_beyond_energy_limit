-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 5, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m5i1 : Form :=
  .cons 0 0 (cons 0 29539 (cons 0 0 (cons 63174 0 (cons 0 0 (cons 0 4372 (cons 0 0 (cons 0 27311 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1202071 0 (cons 0 0 (cons 0 4714876 (cons 0 0 (cons 7102696 0 (cons 0 0 (cons 0 3513770 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 692608 0 (cons 0 0 (cons 0 2741188 (cons 0 0 (cons 3229276 0 (cons 0 0 (cons 0 1180154 nil)))))))) <|
  .cons 0 4 (cons 0 81888 (cons 0 0 (cons 251967 0 (cons 0 0 (cons 0 343832 (cons 0 0 (cons 167788 0 nil))))))) <|
  .cons 0 5 (cons 2662 0 (cons 0 0 (cons 0 11161 (cons 0 0 (cons 3851 0 (cons 0 0 (cons 4784 0 nil))))))) <|
  .cons 1 1 (cons 0 29539 (cons 0 0 (cons 63174 0 (cons 0 0 (cons 0 4372 (cons 0 0 (cons 0 27311 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 692608 (cons 0 0 (cons 2741188 0 (cons 0 0 (cons 0 3229276 (cons 0 0 (cons 1180154 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1202071 0 (cons 0 0 (cons 0 4714876 (cons 0 0 (cons 7102696 0 (cons 0 0 (cons 0 3513770 nil)))))))) <|
  .cons 1 4 (cons 0 2662 (cons 0 0 (cons 11161 0 (cons 0 0 (cons 0 3851 (cons 0 0 (cons 0 4784 nil))))))) <|
  .cons 1 5 (cons 0 81888 (cons 0 0 (cons 251967 0 (cons 0 0 (cons 0 343832 (cons 0 0 (cons 167788 0 nil))))))) <|
  .cons 2 2 (cons 0 256184 (cons 0 0 (cons 0 6154704 (cons 0 0 (cons 17939359 0 (cons 0 0 (cons 0 9204141 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 445308 0 (cons 0 0 (cons 0 1057082 (cons 0 0 (cons 0 287777 (cons 0 0 (cons 782399 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 99013 0 (cons 0 0 (cons 588667 0 (cons 0 0 (cons 0 1452453 (cons 0 0 (cons 769282 0 nil)))))))) <|
  .cons 3 3 (cons 0 256184 (cons 0 0 (cons 0 6154704 (cons 0 0 (cons 17939359 0 (cons 0 0 (cons 0 9204141 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 99013 (cons 0 0 (cons 0 588667 (cons 0 0 (cons 1452453 0 (cons 0 0 (cons 0 769282 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 445308 0 (cons 0 0 (cons 0 1057082 (cons 0 0 (cons 0 287777 (cons 0 0 (cons 782399 0 nil)))))))) <|
  .cons 4 4 (cons 0 40041 (cons 0 0 (cons 34816 0 (cons 0 0 (cons 63346 0 (cons 0 0 (cons 0 27759 nil))))))) <|
  .cons 5 5 (cons 0 40041 (cons 0 0 (cons 34816 0 (cons 0 0 (cons 63346 0 (cons 0 0 (cons 0 27759 nil))))))) <|
  .nil

noncomputable def m5i1_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m5i1_x : Row := (cons 3387392 0 nil)
noncomputable def m5i1_p : Row := (cons 52928 0 nil)

theorem m5i1_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m5i1_t m5i1_x m5i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m5i1_1 : checkHigh 320 8 5 32 (cst 448 0) 256 14 [45, 50, 31, 25, 20, 16, 13, 10, 11, 12, 9, 7, 7] m5i1_t m5i1_x m5i1_p m5i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m5i1_2 : checkHigh 320 8 5 80 (cst 5824 0) 256 14 [45, 50, 42, 35, 21, 17, 13, 10, 8, 8, 7] m5i1_t m5i1_x m5i1_p m5i1 = true := by decide +kernel

theorem m5i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((5 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m5i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m5i1_1 m5i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
