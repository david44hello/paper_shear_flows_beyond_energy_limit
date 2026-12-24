-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L314.Profile

/-!
# One wavevector, A0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L314

open ShearStability.Tube Row

noncomputable def A0 : Form :=
  .cons 0 0 (cons 18485190 0 (cons 0 0 (cons 96362654 0 (cons 0 0 (cons 0 128285927 (cons 0 0 (cons 80623071 0 nil))))))) <|
  .cons 0 3 (cons 7597581 0 (cons 0 0 (cons 0 37160625 (cons 0 0 (cons 27652940 0 (cons 0 0 (cons 1734984 0 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 32321678 (cons 0 0 (cons 7894983 0 (cons 0 0 (cons 0 1252578 (cons 0 0 (cons 0 8091952 nil)))))))) <|
  .cons 1 1 (cons 18485190 0 (cons 0 0 (cons 96362654 0 (cons 0 0 (cons 0 128285927 (cons 0 0 (cons 80623071 0 nil))))))) <|
  .cons 1 2 (cons 0 7597581 (cons 0 0 (cons 37160625 0 (cons 0 0 (cons 0 27652940 (cons 0 0 (cons 0 1734984 nil))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 32321678 (cons 0 0 (cons 7894983 0 (cons 0 0 (cons 0 1252578 (cons 0 0 (cons 0 8091952 nil)))))))) <|
  .cons 2 2 (cons 0 497879 (cons 0 0 (cons 2278505 0 (cons 0 0 (cons 545082 0 (cons 0 0 (cons 0 243316 nil))))))) <|
  .cons 2 5 (cons 0 0 (cons 2295157 0 (cons 0 0 (cons 0 5702463 (cons 0 0 (cons 2718814 0 (cons 0 0 (cons 1214158 0 nil)))))))) <|
  .cons 3 3 (cons 0 497879 (cons 0 0 (cons 2278505 0 (cons 0 0 (cons 545082 0 (cons 0 0 (cons 0 243316 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 2295157 (cons 0 0 (cons 5702463 0 (cons 0 0 (cons 0 2718814 (cons 0 0 (cons 0 1214158 nil)))))))) <|
  .cons 4 4 (cons 0 1733569 (cons 0 0 (cons 11566252 0 (cons 0 0 (cons 0 5158716 (cons 0 0 (cons 2005471 0 nil))))))) <|
  .cons 5 5 (cons 0 1733569 (cons 0 0 (cons 11566252 0 (cons 0 0 (cons 0 5158716 (cons 0 0 (cons 2005471 0 nil))))))) <|
  .nil

noncomputable def A0_t : Row := (cons 0 0 (cons 0 202919336 (cons 0 0 (cons 0 37069448 (cons 0 0 (cons 23996232 0 nil))))))
noncomputable def A0_x : Row := (cons 338243 0 nil)
noncomputable def A0_p : Row := (cons 338243 0 nil)

theorem A0_n : numsOk 1310720 1 10 827 (2 ^ 24) F.tA F.xA F.xA A0_t A0_x A0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A0_1 : checkOne 1310720 1 0 (cst 0 0) 256 14 [18, 15, 12, 13, 14, 11, 12, 13, 14, 11, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 3] A0_t A0_x A0_p A0 = true := by decide +kernel

theorem A0_pos {a : ℝ} (h : a = (0 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 0) (pipeNums_of_ok A0_n (by norm_num) (by norm_num) (by norm_num)) A0_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L314
