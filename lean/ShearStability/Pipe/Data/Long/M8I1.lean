-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 8, interval 1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.Long

open ShearStability.Tube Row

noncomputable def m8i1 : Form :=
  .cons 0 0 (cons 0 22471 (cons 0 0 (cons 14686 0 (cons 0 0 (cons 64248 0 (cons 0 0 (cons 0 54623 nil))))))) <|
  .cons 0 2 (cons 0 0 (cons 1354437 0 (cons 0 0 (cons 0 5296237 (cons 0 0 (cons 7462785 0 (cons 0 0 (cons 0 3449019 nil)))))))) <|
  .cons 0 3 (cons 0 0 (cons 279994 0 (cons 0 0 (cons 0 945501 (cons 0 0 (cons 930785 0 (cons 0 0 (cons 0 265031 nil)))))))) <|
  .cons 0 4 (cons 0 125285 (cons 0 0 (cons 400364 0 (cons 0 0 (cons 0 523091 (cons 0 0 (cons 238923 0 nil))))))) <|
  .cons 0 5 (cons 837 0 (cons 0 0 (cons 0 5301 (cons 0 0 (cons 4874 0 (cons 0 0 (cons 0 371 nil))))))) <|
  .cons 1 1 (cons 0 22471 (cons 0 0 (cons 14686 0 (cons 0 0 (cons 64248 0 (cons 0 0 (cons 0 54623 nil))))))) <|
  .cons 1 2 (cons 0 0 (cons 0 279994 (cons 0 0 (cons 945501 0 (cons 0 0 (cons 0 930785 (cons 0 0 (cons 265031 0 nil)))))))) <|
  .cons 1 3 (cons 0 0 (cons 1354437 0 (cons 0 0 (cons 0 5296237 (cons 0 0 (cons 7462785 0 (cons 0 0 (cons 0 3449019 nil)))))))) <|
  .cons 1 4 (cons 0 837 (cons 0 0 (cons 5301 0 (cons 0 0 (cons 0 4874 (cons 0 0 (cons 371 0 nil))))))) <|
  .cons 1 5 (cons 0 125285 (cons 0 0 (cons 400364 0 (cons 0 0 (cons 0 523091 (cons 0 0 (cons 238923 0 nil))))))) <|
  .cons 2 2 (cons 0 404779 (cons 0 0 (cons 0 2440806 (cons 0 0 (cons 4820312 0 (cons 0 0 (cons 320482 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 388669 0 (cons 0 0 (cons 0 733413 (cons 0 0 (cons 0 674166 (cons 0 0 (cons 839880 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 45581 (cons 0 0 (cons 1222691 0 (cons 0 0 (cons 0 2270633 (cons 0 0 (cons 1095207 0 nil)))))))) <|
  .cons 3 3 (cons 0 404779 (cons 0 0 (cons 0 2440806 (cons 0 0 (cons 4820312 0 (cons 0 0 (cons 320482 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 45581 0 (cons 0 0 (cons 0 1222691 (cons 0 0 (cons 2270633 0 (cons 0 0 (cons 0 1095207 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 388669 0 (cons 0 0 (cons 0 733413 (cons 0 0 (cons 0 674166 (cons 0 0 (cons 839880 0 nil)))))))) <|
  .cons 4 4 (cons 0 40056 (cons 0 0 (cons 26565 0 (cons 0 0 (cons 46709 0 (cons 0 0 (cons 4075 0 nil))))))) <|
  .cons 5 5 (cons 0 40056 (cons 0 0 (cons 26565 0 (cons 0 0 (cons 46709 0 (cons 0 0 (cons 4075 0 nil))))))) <|
  .nil

noncomputable def m8i1_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m8i1_x : Row := (cons 3387392 0 nil)
noncomputable def m8i1_p : Row := (cons 52928 0 nil)

theorem m8i1_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 65536 0) (cst 65536 0) m8i1_t m8i1_x m8i1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m8i1_1 : checkHigh 320 8 8 32 (cst 448 0) 256 14 [60, 50, 31, 25, 20, 16, 13, 10, 11, 8, 6, 4, 2] m8i1_t m8i1_x m8i1_p m8i1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m8i1_2 : checkHigh 320 8 8 80 (cst 5824 0) 256 14 [60, 50, 42, 35, 15, 12, 9, 9, 9, 6, 6, 3] m8i1_t m8i1_x m8i1_p m8i1 = true := by decide +kernel

theorem m8i1_pos {a : ℝ} (h1 : (4 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) (rf (cst 65536 0) (2 ^ 21)) a ((8 : ℕ) : ℤ) := by
  exact modePos_high_on (A := 32) (H := 24) (pipeNums_of_ok m8i1_n (by norm_num) (by norm_num) (by norm_num)) (by norm_num) m8i1_1 m8i1_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.Long
