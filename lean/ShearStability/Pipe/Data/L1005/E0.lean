-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, E0
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def E0 : Form :=
  .cons 0 0 (cons 18753367 0 (cons 0 0 (cons 86952756 0 (cons 0 0 (cons 0 109750513 (cons 0 0 (cons 71636483 0 nil))))))) <|
  .cons 0 3 (cons 7816870 0 (cons 0 0 (cons 0 43247223 (cons 0 0 (cons 44998435 0 (cons 0 0 (cons 0 9976299 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 31659215 (cons 0 0 (cons 11561254 0 (cons 0 0 (cons 0 7719207 (cons 0 0 (cons 0 6304034 nil)))))))) <|
  .cons 1 1 (cons 18753367 0 (cons 0 0 (cons 86952756 0 (cons 0 0 (cons 0 109750513 (cons 0 0 (cons 71636483 0 nil))))))) <|
  .cons 1 2 (cons 0 7816870 (cons 0 0 (cons 43247223 0 (cons 0 0 (cons 0 44998435 (cons 0 0 (cons 9976299 0 nil))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 31659215 (cons 0 0 (cons 11561254 0 (cons 0 0 (cons 0 7719207 (cons 0 0 (cons 0 6304034 nil)))))))) <|
  .cons 2 2 (cons 0 476421 (cons 0 0 (cons 2063580 0 (cons 0 0 (cons 669018 0 (cons 0 0 (cons 0 176158 nil))))))) <|
  .cons 2 5 (cons 0 0 (cons 1907807 0 (cons 0 0 (cons 0 4302938 (cons 0 0 (cons 2706079 0 (cons 0 0 (cons 150731 0 nil)))))))) <|
  .cons 3 3 (cons 0 476421 (cons 0 0 (cons 2063580 0 (cons 0 0 (cons 669018 0 (cons 0 0 (cons 0 176158 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 1907807 (cons 0 0 (cons 4302938 0 (cons 0 0 (cons 0 2706079 (cons 0 0 (cons 0 150731 nil)))))))) <|
  .cons 4 4 (cons 0 1622082 (cons 0 0 (cons 10433902 0 (cons 0 0 (cons 0 4060932 (cons 0 0 (cons 1989781 0 nil))))))) <|
  .cons 5 5 (cons 0 1622082 (cons 0 0 (cons 10433902 0 (cons 0 0 (cons 0 4060932 (cons 0 0 (cons 1989781 0 nil))))))) <|
  .nil

noncomputable def E0_t : Row := (cons 0 0 (cons 0 213385216 nil))
noncomputable def E0_x : Row := nil
noncomputable def E0_p : Row := nil

theorem E0_n : numsOk 1310720 1 5 407 (2 ^ 21) tB nil nil E0_t E0_x E0_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem E0_1 : checkOne 1310720 1 0 (cst 0 0) 256 14 [18, 15, 16, 13, 14, 15, 12, 13, 14, 11, 12, 9, 9, 9, 9, 13, 14, 11, 9, 9, 8, 3] E0_t E0_x E0_p E0 = true := by decide +kernel

theorem E0_pos {a : ℝ} (h : a = (0 : ℝ)) : ModePos ((5 : ℕ) / (407 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 0) (pipeNums_of_ok E0_n (by norm_num) (by norm_num) (by norm_num)) E0_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
