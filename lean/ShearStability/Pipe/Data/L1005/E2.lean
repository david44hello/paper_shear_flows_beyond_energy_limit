-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, E2
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def E2 : Form :=
  .cons 0 0 (cons 253056 0 (cons 0 0 (cons 923827 0 (cons 0 0 (cons 0 618580 (cons 0 0 (cons 233740 0 nil))))))) <|
  .cons 0 2 (cons 164492 0 (cons 0 0 (cons 1498113 0 (cons 0 0 (cons 1020494 0 (cons 0 0 (cons 0 630140 nil))))))) <|
  .cons 0 3 (cons 926277 0 (cons 0 0 (cons 0 5336877 (cons 0 0 (cons 6557767 0 (cons 0 0 (cons 0 2236228 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 322934 (cons 0 0 (cons 0 203977 (cons 0 0 (cons 210171 0 (cons 0 0 (cons 0 84119 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 28388 0 (cons 0 0 (cons 0 192506 (cons 0 0 (cons 219831 0 (cons 0 0 (cons 0 65771 nil)))))))) <|
  .cons 1 1 (cons 253056 0 (cons 0 0 (cons 923827 0 (cons 0 0 (cons 0 618580 (cons 0 0 (cons 233740 0 nil))))))) <|
  .cons 1 2 (cons 0 926277 (cons 0 0 (cons 5336877 0 (cons 0 0 (cons 0 6557767 (cons 0 0 (cons 2236228 0 nil))))))) <|
  .cons 1 3 (cons 164492 0 (cons 0 0 (cons 1498113 0 (cons 0 0 (cons 1020494 0 (cons 0 0 (cons 0 630140 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 0 28388 (cons 0 0 (cons 192506 0 (cons 0 0 (cons 0 219831 (cons 0 0 (cons 65771 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 322934 (cons 0 0 (cons 0 203977 (cons 0 0 (cons 210171 0 (cons 0 0 (cons 0 84119 nil)))))))) <|
  .cons 2 2 (cons 0 453585 (cons 0 0 (cons 2953051 0 (cons 0 0 (cons 1771661 0 (cons 0 0 (cons 0 837610 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 23191 0 (cons 0 0 (cons 0 1009511 (cons 0 0 (cons 491484 0 (cons 0 0 (cons 0 68313 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 92671 0 (cons 0 0 (cons 0 210790 (cons 0 0 (cons 201584 0 (cons 0 0 (cons 0 44146 nil)))))))) <|
  .cons 3 3 (cons 0 453585 (cons 0 0 (cons 2953051 0 (cons 0 0 (cons 1771661 0 (cons 0 0 (cons 0 837610 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 0 92671 (cons 0 0 (cons 210790 0 (cons 0 0 (cons 0 201584 (cons 0 0 (cons 44146 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 23191 0 (cons 0 0 (cons 0 1009511 (cons 0 0 (cons 491484 0 (cons 0 0 (cons 0 68313 nil)))))))) <|
  .cons 4 4 (cons 0 30957 (cons 0 0 (cons 179548 0 (cons 0 0 (cons 0 90103 (cons 0 0 (cons 29252 0 nil))))))) <|
  .cons 5 5 (cons 0 30957 (cons 0 0 (cons 179548 0 (cons 0 0 (cons 0 90103 (cons 0 0 (cons 29252 0 nil))))))) <|
  .nil

noncomputable def E2_t : Row := (cons 0 0 (cons 0 26673152 nil))
noncomputable def E2_x : Row := nil
noncomputable def E2_p : Row := nil

theorem E2_n : numsOk 320 8 5 407 (2 ^ 21) tB nil nil E2_t E2_x E2_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem E2_1 : checkOne 320 8 5 (cst 25 0) 256 14 [18, 15, 12, 13, 10, 11, 12, 9, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 9, 6, 6, 6, 6, 6, 6, 6, 6, 3] E2_t E2_x E2_p E2 = true := by decide +kernel

theorem E2_pos {a : ℝ} (h : a = (5 / 8 : ℝ)) : ModePos ((5 : ℕ) / (407 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 5) (pipeNums_of_ok E2_n (by norm_num) (by norm_num) (by norm_num)) E2_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
