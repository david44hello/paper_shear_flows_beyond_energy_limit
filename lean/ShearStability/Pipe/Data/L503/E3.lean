-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L503.Profile

/-!
# One wavevector, E3
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L503

open ShearStability.Tube Row

noncomputable def E3 : Form :=
  .cons 0 0 (cons 72633 0 (cons 0 0 (cons 474643 0 (cons 0 0 (cons 0 428699 (cons 0 0 (cons 112882 0 nil))))))) <|
  .cons 0 2 (cons 176330 0 (cons 0 0 (cons 2478822 0 (cons 0 0 (cons 0 1638913 (cons 0 0 (cons 783087 0 nil))))))) <|
  .cons 0 3 (cons 672870 0 (cons 0 0 (cons 0 4568632 (cons 0 0 (cons 6949765 0 (cons 0 0 (cons 0 3098759 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 107805 (cons 0 0 (cons 0 20168 (cons 0 0 (cons 0 103045 (cons 0 0 (cons 114346 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 77345 (cons 0 0 (cons 0 12016 (cons 0 0 (cons 333664 0 (cons 0 0 (cons 0 254777 nil)))))))) <|
  .cons 1 1 (cons 72633 0 (cons 0 0 (cons 474643 0 (cons 0 0 (cons 0 428699 (cons 0 0 (cons 112882 0 nil))))))) <|
  .cons 1 2 (cons 0 672870 (cons 0 0 (cons 4568632 0 (cons 0 0 (cons 0 6949765 (cons 0 0 (cons 3098759 0 nil))))))) <|
  .cons 1 3 (cons 176330 0 (cons 0 0 (cons 2478822 0 (cons 0 0 (cons 0 1638913 (cons 0 0 (cons 783087 0 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 77345 0 (cons 0 0 (cons 12016 0 (cons 0 0 (cons 0 333664 (cons 0 0 (cons 254777 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 107805 (cons 0 0 (cons 0 20168 (cons 0 0 (cons 0 103045 (cons 0 0 (cons 114346 0 nil)))))))) <|
  .cons 2 2 (cons 0 421353 (cons 0 0 (cons 5285038 0 (cons 0 0 (cons 0 1299687 (cons 0 0 (cons 2198591 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 47157 (cons 0 0 (cons 0 387603 (cons 0 0 (cons 0 598357 (cons 0 0 (cons 517089 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 274312 (cons 0 0 (cons 836831 0 (cons 0 0 (cons 0 137779 (cons 0 0 (cons 0 419976 nil)))))))) <|
  .cons 3 3 (cons 0 421353 (cons 0 0 (cons 5285038 0 (cons 0 0 (cons 0 1299687 (cons 0 0 (cons 2198591 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 274312 0 (cons 0 0 (cons 0 836831 (cons 0 0 (cons 137779 0 (cons 0 0 (cons 419976 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 47157 (cons 0 0 (cons 0 387603 (cons 0 0 (cons 0 598357 (cons 0 0 (cons 517089 0 nil)))))))) <|
  .cons 4 4 (cons 0 24752 (cons 0 0 (cons 59695 0 (cons 0 0 (cons 46744 0 (cons 0 0 (cons 0 34031 nil))))))) <|
  .cons 5 5 (cons 0 24752 (cons 0 0 (cons 59695 0 (cons 0 0 (cons 46744 0 (cons 0 0 (cons 0 34031 nil))))))) <|
  .nil

noncomputable def E3_t : Row := (cons 0 0 (cons 0 26673152 nil))
noncomputable def E3_x : Row := nil
noncomputable def E3_p : Row := nil

theorem E3_n : numsOk 320 8 5 407 (2 ^ 21) tB nil nil E3_t E3_x E3_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem E3_1 : checkOne 320 8 15 (cst 225 0) 256 14 [33, 20, 16, 18, 20, 16, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 5] E3_t E3_x E3_p E3 = true := by decide +kernel

theorem E3_pos {a : ℝ} (h : a = (15 / 8 : ℝ)) : ModePos ((5 : ℕ) / (407 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 15) (pipeNums_of_ok E3_n (by norm_num) (by norm_num) (by norm_num)) E3_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L503
