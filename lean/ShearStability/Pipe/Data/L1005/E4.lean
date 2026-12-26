-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShearStability.Pipe.Data.L1005.Profile

/-!
# One wavevector, E4
-/

@[expose] public section

namespace ShearStability.Cert.PipeData.L1005

open ShearStability.Tube Row

noncomputable def E4 : Form :=
  .cons 0 0 (cons 763306 0 (cons 0 0 (cons 1482845 0 (cons 0 0 (cons 357032 0 (cons 0 0 (cons 0 990600 nil))))))) <|
  .cons 0 2 (cons 489675 0 (cons 0 0 (cons 3988756 0 (cons 0 0 (cons 981133 0 (cons 0 0 (cons 0 1284254 nil))))))) <|
  .cons 0 3 (cons 1808927 0 (cons 0 0 (cons 0 11144048 (cons 0 0 (cons 15822159 0 (cons 0 0 (cons 0 6589422 nil))))))) <|
  .cons 0 4 (cons 0 0 (cons 0 665214 (cons 0 0 (cons 0 689214 (cons 0 0 (cons 141635 0 (cons 0 0 (cons 409350 0 nil)))))))) <|
  .cons 0 5 (cons 0 0 (cons 0 115709 (cons 0 0 (cons 0 504573 (cons 0 0 (cons 1503554 0 (cons 0 0 (cons 0 927443 nil)))))))) <|
  .cons 1 1 (cons 763306 0 (cons 0 0 (cons 1482845 0 (cons 0 0 (cons 357032 0 (cons 0 0 (cons 0 990600 nil))))))) <|
  .cons 1 2 (cons 0 1808927 (cons 0 0 (cons 11144048 0 (cons 0 0 (cons 0 15822159 (cons 0 0 (cons 6589422 0 nil))))))) <|
  .cons 1 3 (cons 489675 0 (cons 0 0 (cons 3988756 0 (cons 0 0 (cons 981133 0 (cons 0 0 (cons 0 1284254 nil))))))) <|
  .cons 1 4 (cons 0 0 (cons 115709 0 (cons 0 0 (cons 504573 0 (cons 0 0 (cons 0 1503554 (cons 0 0 (cons 927443 0 nil)))))))) <|
  .cons 1 5 (cons 0 0 (cons 0 665214 (cons 0 0 (cons 0 689214 (cons 0 0 (cons 141635 0 (cons 0 0 (cons 409350 0 nil)))))))) <|
  .cons 2 2 (cons 0 321875 (cons 0 0 (cons 4091164 0 (cons 0 0 (cons 901392 0 (cons 0 0 (cons 249514 0 nil))))))) <|
  .cons 2 4 (cons 0 0 (cons 0 3769 (cons 0 0 (cons 0 1827771 (cons 0 0 (cons 92805 0 (cons 0 0 (cons 566544 0 nil)))))))) <|
  .cons 2 5 (cons 0 0 (cons 0 322009 (cons 0 0 (cons 1069443 0 (cons 0 0 (cons 0 230885 (cons 0 0 (cons 0 458673 nil)))))))) <|
  .cons 3 3 (cons 0 321875 (cons 0 0 (cons 4091164 0 (cons 0 0 (cons 901392 0 (cons 0 0 (cons 249514 0 nil))))))) <|
  .cons 3 4 (cons 0 0 (cons 322009 0 (cons 0 0 (cons 0 1069443 (cons 0 0 (cons 230885 0 (cons 0 0 (cons 458673 0 nil)))))))) <|
  .cons 3 5 (cons 0 0 (cons 0 3769 (cons 0 0 (cons 0 1827771 (cons 0 0 (cons 92805 0 (cons 0 0 (cons 566544 0 nil)))))))) <|
  .cons 4 4 (cons 0 114338 (cons 0 0 (cons 452520 0 (cons 0 0 (cons 0 16028 (cons 0 0 (cons 0 81824 nil))))))) <|
  .cons 5 5 (cons 0 114338 (cons 0 0 (cons 452520 0 (cons 0 0 (cons 0 16028 (cons 0 0 (cons 0 81824 nil))))))) <|
  .nil

noncomputable def E4_t : Row := (cons 0 0 (cons 0 53346304 nil))
noncomputable def E4_x : Row := nil
noncomputable def E4_p : Row := nil

theorem E4_n : numsOk 5120 4 5 407 (2 ^ 21) tB nil nil E4_t E4_x E4_p = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem E4_1 : checkOne 5120 4 5 (cst 25 0) 256 14 [13, 10, 11, 9, 9, 9, 9, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] E4_t E4_x E4_p E4 = true := by decide +kernel

theorem E4_pos {a : ℝ} (h : a = (5 / 4 : ℝ)) : ModePos ((5 : ℕ) / (407 : ℕ) : ℝ) (rf tB (2 ^ 21)) (rf nil (2 ^ 21)) (rf nil (2 ^ 21)) a ((1 : ℕ) : ℤ) := by
  rw [Nat.cast_one]
  exact modePos_one_at (A := 5) (pipeNums_of_ok E4_n (by norm_num) (by norm_num) (by norm_num)) E4_1 (by norm_num) (by rw [h]; norm_num)


end ShearStability.Cert.PipeData.L1005
