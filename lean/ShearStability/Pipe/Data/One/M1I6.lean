-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Cert.Length

/-!
# The angular number 1, interval 6
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.One

open ShearStability.Tube Row

noncomputable def m1i6 : Form :=
  .cons 0 0 (cons 0 12780 (cons 0 0 (cons 67735 0 (cons 0 0 (cons 0 52467 (cons 0 0 (cons 586 0 nil))))))) <|
  .cons 0 2 (cons 404788 0 (cons 0 0 (cons 0 1204941 (cons 0 0 (cons 2771785 0 (cons 0 0 (cons 0 1837087 nil))))))) <|
  .cons 0 3 (cons 209509 0 (cons 0 0 (cons 0 616521 (cons 0 0 (cons 448657 0 (cons 0 0 (cons 0 41687 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 169153 (cons 0 0 (cons 580803 0 (cons 0 0 (cons 0 729724 (cons 0 0 (cons 316294 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 24813 0 (cons 0 0 (cons 0 123999 (cons 0 0 (cons 179510 0 (cons 0 0 (cons 0 80379 nil)))))))) <|
  .cons 1 1 (cons 0 12780 (cons 0 0 (cons 67735 0 (cons 0 0 (cons 0 52467 (cons 0 0 (cons 586 0 nil))))))) <|
  .cons 1 2 (cons 0 209509 (cons 0 0 (cons 616521 0 (cons 0 0 (cons 0 448657 (cons 0 0 (cons 41687 0 nil))))))) <|
  .cons 1 3 (cons 404788 0 (cons 0 0 (cons 0 1204941 (cons 0 0 (cons 2771785 0 (cons 0 0 (cons 0 1837087 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 24813 (cons 0 0 (cons 123999 0 (cons 0 0 (cons 0 179510 (cons 0 0 (cons 80379 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 169153 (cons 0 0 (cons 580803 0 (cons 0 0 (cons 0 729724 (cons 0 0 (cons 316294 0 nil)))))))) <|
  .cons 2 2 (cons 0 126226 (cons 0 0 (cons 0 4210723 (cons 0 0 (cons 16047854 0 (cons 0 0 (cons 0 8629119 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 887664 0 (cons 0 0 (cons 0 2484508 (cons 0 0 (cons 1790375 0 (cons 0 0 (cons 0 231837 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 3004 (cons 0 0 (cons 170886 0 (cons 0 0 (cons 0 169166 (cons 0 0 (cons 0 207 nil)))))))) <|
  .cons 3 3 (cons 0 126226 (cons 0 0 (cons 0 4210723 (cons 0 0 (cons 16047854 0 (cons 0 0 (cons 0 8629119 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 3004 0 (cons 0 0 (cons 0 170886 (cons 0 0 (cons 169166 0 (cons 0 0 (cons 207 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 887664 0 (cons 0 0 (cons 0 2484508 (cons 0 0 (cons 1790375 0 (cons 0 0 (cons 0 231837 nil)))))))) <|
  .cons 4 4 (cons 0 22349 (cons 0 0 (cons 149346 0 (cons 0 0 (cons 0 281220 (cons 0 0 (cons 180308 0 nil))))))) <|
  .cons 5 5 (cons 0 22349 (cons 0 0 (cons 149346 0 (cons 0 0 (cons 0 281220 (cons 0 0 (cons 180308 0 nil))))))) <|
  .nil

noncomputable def m1i6_t : Row := (cons 0 0 (cons 0 27099136 nil))
noncomputable def m1i6_x : Row := (cons 2752256 0 nil)
noncomputable def m1i6_p : Row := (cons 43004 0 nil)

theorem m1i6_n : numsOk 320 8 10 827 (2 ^ 21) tB (cst 53248 0) (cst 53248 0) m1i6_t m1i6_x m1i6_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i6_1 : checkOne 320 8 52 (cst 2508 0) 256 14 [45, 37, 30, 33, 20, 16, 13, 14, 15, 12, 11, 7, 3] m1i6_t m1i6_x m1i6_p m1i6 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem m1i6_2 : checkOne 320 8 80 (cst 6204 0) 256 14 [33, 36, 40, 33, 27, 22, 18, 15, 12, 8, 6, 4, 2] m1i6_t m1i6_x m1i6_p m1i6 = true := by decide +kernel

theorem m1i6_pos {a : ℝ} (h1 : (13 / 2 : ℝ) ≤ a) (h2 : a ≤ (10 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) (rf (cst 53248 0) (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_on (A := 52) (H := 14) (pipeNums_of_ok m1i6_n (by norm_num) (by norm_num) (by norm_num)) m1i6_1 m1i6_2 (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)


end ShearStability.Cert.PipeData.One
