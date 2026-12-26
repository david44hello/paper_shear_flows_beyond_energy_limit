-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, E5
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def E5 : Form :=
  .cons 0 0 (cons 33997 0 (cons 0 0 (cons 108374 0 (cons 0 0 (cons 0 61240 (cons 0 0 (cons 0 5590 nil))))))) <|
  .cons 0 2 (cons 112766 0 (cons 0 0 (cons 1169410 0 (cons 0 0 (cons 0 388547 (cons 0 0 (cons 88397 0 nil))))))) <|
  .cons 0 3 (cons 405919 0 (cons 0 0 (cons 0 2503639 (cons 0 0 (cons 3666096 0 (cons 0 0 (cons 0 1594145 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 35756 (cons 0 0 (cons 0 16396 (cons 0 0 (cons 0 13786 (cons 0 0 (cons 28445 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 13226 (cons 0 0 (cons 0 13094 (cons 0 0 (cons 84049 0 (cons 0 0 (cons 0 60826 nil)))))))) <|
  .cons 1 1 (cons 33997 0 (cons 0 0 (cons 108374 0 (cons 0 0 (cons 0 61240 (cons 0 0 (cons 0 5590 nil))))))) <|
  .cons 1 2 (cons 0 405919 (cons 0 0 (cons 2503639 0 (cons 0 0 (cons 0 3666096 (cons 0 0 (cons 1594145 0 nil))))))) <|
  .cons 1 3 (cons 112766 0 (cons 0 0 (cons 1169410 0 (cons 0 0 (cons 0 388547 (cons 0 0 (cons 88397 0 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 13226 0 (cons 0 0 (cons 13094 0 (cons 0 0 (cons 0 84049 (cons 0 0 (cons 60826 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 35756 (cons 0 0 (cons 0 16396 (cons 0 0 (cons 0 13786 (cons 0 0 (cons 28445 0 nil)))))))) <|
  .cons 2 2 (cons 0 337757 (cons 0 0 (cons 4838992 0 (cons 0 0 (cons 0 325019 (cons 0 0 (cons 1266121 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 12726 (cons 0 0 (cons 0 313018 (cons 0 0 (cons 0 158294 (cons 0 0 (cons 206025 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 101265 (cons 0 0 (cons 353882 0 (cons 0 0 (cons 0 89339 (cons 0 0 (cons 0 156728 nil)))))))) <|
  .cons 3 3 (cons 0 337757 (cons 0 0 (cons 4838992 0 (cons 0 0 (cons 0 325019 (cons 0 0 (cons 1266121 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 101265 0 (cons 0 0 (cons 0 353882 (cons 0 0 (cons 89339 0 (cons 0 0 (cons 156728 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 12726 (cons 0 0 (cons 0 313018 (cons 0 0 (cons 0 158294 (cons 0 0 (cons 206025 0 nil)))))))) <|
  .cons 4 4 (cons 0 6684 (cons 0 0 (cons 21164 0 (cons 0 0 (cons 6511 0 (cons 0 0 (cons 0 7872 nil))))))) <|
  .cons 5 5 (cons 0 6684 (cons 0 0 (cons 21164 0 (cons 0 0 (cons 6511 0 (cons 0 0 (cons 0 7872 nil))))))) <|
  .nil

noncomputable def E5_t : Row := (cons 0 0 (cons 0 13336576 nil))
noncomputable def E5_x : Row := nil
noncomputable def E5_p : Row := nil

theorem E5_n : numsOk 20 16 5 407 (2 ^ 21) tB nil nil E5_t E5_x E5_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem E5_1 : checkOne 20 16 25 (cst 625 0) 256 14 [24, 15, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4] E5_t E5_x E5_p E5 = true := by decide +kernel

theorem E5_pos {a : ℝ} (h : a = (25 / 16 : ℝ)) : ModePos ((5 : ℕ) / (407 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 25) (pipeNums_of_ok E5_n (by norm_num) (by norm_num) (by norm_num)) E5_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
