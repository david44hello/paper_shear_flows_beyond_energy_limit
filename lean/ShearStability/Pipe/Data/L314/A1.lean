-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L314.Profile

/-!
# One wavevector, A1
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L314

open ShearStability.Tube Row

noncomputable def A1 : Form :=
  .cons 0 0 (cons 18493564 0 (cons 0 0 (cons 0 11205421 (cons 0 0 (cons 80988563 0 (cons 0 0 (cons 0 52998285 nil))))))) <|
  .cons 0 2 (cons 2380222 0 (cons 0 0 (cons 5880386 0 (cons 0 0 (cons 29171809 0 (cons 0 0 (cons 0 19546415 nil))))))) <|
  .cons 0 3 (cons 9404875 0 (cons 0 0 (cons 0 55402397 (cons 0 0 (cons 72782895 0 (cons 0 0 (cons 0 27333542 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 6439520 (cons 0 0 (cons 0 28758075 (cons 0 0 (cons 11438785 0 (cons 0 0 (cons 5810840 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 1495609 0 (cons 0 0 (cons 0 24607398 (cons 0 0 (cons 40726408 0 (cons 0 0 (cons 0 18118235 nil)))))))) <|
  .cons 1 1 (cons 18493564 0 (cons 0 0 (cons 0 11205421 (cons 0 0 (cons 80988563 0 (cons 0 0 (cons 0 52998285 nil))))))) <|
  .cons 1 2 (cons 0 9404875 (cons 0 0 (cons 55402397 0 (cons 0 0 (cons 0 72782895 (cons 0 0 (cons 27333542 0 nil))))))) <|
  .cons 1 3 (cons 2380222 0 (cons 0 0 (cons 5880386 0 (cons 0 0 (cons 29171809 0 (cons 0 0 (cons 0 19546415 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 1495609 (cons 0 0 (cons 24607398 0 (cons 0 0 (cons 0 40726408 (cons 0 0 (cons 18118235 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 6439520 (cons 0 0 (cons 0 28758075 (cons 0 0 (cons 11438785 0 (cons 0 0 (cons 5810840 0 nil)))))))) <|
  .cons 2 2 (cons 0 101386 (cons 0 0 (cons 2460928 0 (cons 0 0 (cons 3616159 0 (cons 0 0 (cons 0 1535317 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 1110908 0 (cons 0 0 (cons 0 11708993 (cons 0 0 (cons 3995139 0 (cons 0 0 (cons 1575068 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 1850089 (cons 0 0 (cons 3228419 0 (cons 0 0 (cons 286252 0 (cons 0 0 (cons 0 1337625 nil)))))))) <|
  .cons 3 3 (cons 0 101386 (cons 0 0 (cons 2460928 0 (cons 0 0 (cons 3616159 0 (cons 0 0 (cons 0 1535317 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 1850089 0 (cons 0 0 (cons 0 3228419 (cons 0 0 (cons 0 286252 (cons 0 0 (cons 1337625 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 1110908 0 (cons 0 0 (cons 0 11708993 (cons 0 0 (cons 3995139 0 (cons 0 0 (cons 1575068 0 nil)))))))) <|
  .cons 4 4 (cons 0 2106316 (cons 0 0 (cons 9274230 0 (cons 0 0 (cons 0 2218104 (cons 0 0 (cons 0 370250 nil))))))) <|
  .cons 5 5 (cons 0 2106316 (cons 0 0 (cons 9274230 0 (cons 0 0 (cons 0 2218104 (cons 0 0 (cons 0 370250 nil))))))) <|
  .nil

noncomputable def A1_t : Row := (cons 0 0 (cons 0 202919336 (cons 0 0 (cons 0 37069448 (cons 0 0 (cons 23996232 0 nil))))))
noncomputable def A1_x : Row := (cons 338243 0 nil)
noncomputable def A1_p : Row := (cons 338243 0 nil)

theorem A1_n : numsOk 1310720 1 10 827 (2 ^ 24) F.tA F.xA F.xA A1_t A1_x A1_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem A1_1 : checkOne 1310720 1 1 (cst 1 0) 256 14 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1] A1_t A1_x A1_p A1 = true := by decide +kernel

theorem A1_pos {a : ℝ} (h : a = (1 : ℝ)) : ModePos ((10 : ℕ) / (827 : ℕ) : ℝ) (rf F.tA (2 ^ 24)) (rf F.xA (2 ^ 24)) (rf F.xA (2 ^ 24)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 1) (pipeNums_of_ok A1_n (by norm_num) (by norm_num) (by norm_num)) A1_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L314
