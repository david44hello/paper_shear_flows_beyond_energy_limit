-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L314.Profile

/-!
# One wavevector, A2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L314

open ShearStability.Tube Row

noncomputable def A2 : Form :=
  .cons 0 0 (cons 3546761 0 (cons 0 0 (cons 21478837 0 (cons 0 0 (cons 0 10110799 (cons 0 0 (cons 0 1890490 nil))))))) <|
  .cons 0 2 (cons 1312408 0 (cons 0 0 (cons 14038023 0 (cons 0 0 (cons 419308 0 (cons 0 0 (cons 0 2526997 nil))))))) <|
  .cons 0 3 (cons 5083334 0 (cons 0 0 (cons 0 37931778 (cons 0 0 (cons 57425917 0 (cons 0 0 (cons 0 24808748 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 3164600 (cons 0 0 (cons 0 9286093 (cons 0 0 (cons 979980 0 (cons 0 0 (cons 4655524 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 2894048 (cons 0 0 (cons 0 11741150 (cons 0 0 (cons 33771141 0 (cons 0 0 (cons 0 19417225 nil)))))))) <|
  .cons 1 1 (cons 3546761 0 (cons 0 0 (cons 21478837 0 (cons 0 0 (cons 0 10110799 (cons 0 0 (cons 0 1890490 nil))))))) <|
  .cons 1 2 (cons 0 5083334 (cons 0 0 (cons 37931778 0 (cons 0 0 (cons 0 57425917 (cons 0 0 (cons 24808748 0 nil))))))) <|
  .cons 1 3 (cons 1312408 0 (cons 0 0 (cons 14038023 0 (cons 0 0 (cons 419308 0 (cons 0 0 (cons 0 2526997 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 2894048 0 (cons 0 0 (cons 11741150 0 (cons 0 0 (cons 0 33771141 (cons 0 0 (cons 19417225 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 3164600 (cons 0 0 (cons 0 9286093 (cons 0 0 (cons 979980 0 (cons 0 0 (cons 4655524 0 nil)))))))) <|
  .cons 2 2 (cons 0 423656 (cons 0 0 (cons 4152047 0 (cons 0 0 (cons 1972282 0 (cons 0 0 (cons 0 69468 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 816306 0 (cons 0 0 (cons 0 7293536 (cons 0 0 (cons 0 516998 (cons 0 0 (cons 3069316 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 2768304 (cons 0 0 (cons 5510934 0 (cons 0 0 (cons 1421988 0 (cons 0 0 (cons 0 3951955 nil)))))))) <|
  .cons 3 3 (cons 0 423656 (cons 0 0 (cons 4152047 0 (cons 0 0 (cons 1972282 0 (cons 0 0 (cons 0 69468 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 2768304 0 (cons 0 0 (cons 0 5510934 (cons 0 0 (cons 0 1421988 (cons 0 0 (cons 3951955 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 816306 0 (cons 0 0 (cons 0 7293536 (cons 0 0 (cons 0 516998 (cons 0 0 (cons 3069316 0 nil)))))))) <|
  .cons 4 4 (cons 0 1720137 (cons 0 0 (cons 4847936 0 (cons 0 0 (cons 302998 0 (cons 0 0 (cons 0 445577 nil))))))) <|
  .cons 5 5 (cons 0 1720137 (cons 0 0 (cons 4847936 0 (cons 0 0 (cons 302998 0 (cons 0 0 (cons 0 445577 nil))))))) <|
  .nil

noncomputable def A2_t : Row := (cons 0 0 (cons 0 202919336 (cons 0 0 (cons 0 37069448 (cons 0 0 (cons 23996232 0 nil))))))
noncomputable def A2_x : Row := (cons 338243 0 nil)
noncomputable def A2_p : Row := (cons 338243 0 nil)

theorem A2_n : numsOk 1310720 1 10 827 (2 ^ 24) F.tA F.xA F.xA A2_t A2_x A2_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A2_1 : checkOne 1310720 1 2 (cst 4 0) 256 14 [33, 20, 22, 18, 20, 22, 18, 15, 16, 13, 14, 15, 12, 9, 9] A2_t A2_x A2_p A2 = true := by decide +kernel

theorem A2_pos {a : ℝ} (h : a = (2 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 2) (pipeNums_of_ok A2_n (by norm_num) (by norm_num) (by norm_num)) A2_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L314
